#!/usr/bin/env python3
"""Divide indivisible things among three people.

    python3 share.py FIRST SECOND CHOOSER [--goods NAMES] [--names NAMES] [--eps E] [--quiet]

FIRST, SECOND and CHOOSER are comma-separated lists of nonnegative numbers, one per thing, in the
same order.  The division printed has these properties, which are checked again from the raw
numbers before anything is printed:

  * the chooser values their own bundle at least as much as each other bundle;
  * the first and the second person each value their own bundle at least as much as each other
    bundle with any one thing taken out of it (EFX).

With --eps E (0 < E < 1/2) only the first person's guarantee is relaxed, by the factor 1-2E.
This is the method of Section 5 of the paper; the step numbers below are those of Section 4.
Only the Python standard library is used.
"""
import argparse
import sys
from collections import Counter
from fractions import Fraction
from math import lcm


class MethodError(Exception):
    """A step ended in a way that the proof excludes."""


class Solution(Exception):
    pass


class Better(Exception):
    pass


def goods_of(S):
    """The single goods of the bundle S; bundles are bit masks."""
    while S:
        g = S & -S
        yield g
        S ^= g


def additive(weights):
    """Value function of a bundle for nonnegative integer weights."""
    weight = {1 << i: w for i, w in enumerate(weights)}
    known = {0: 0}

    def value(S):
        if S not in known:
            if len(known) > 200000:
                known.clear()
            known[S] = sum(weight[g] for g in goods_of(S))
        return known[S]
    return value


def with_count(weights):
    """(m+1) w + 1: every good is worth something, and comparisons of w are never reversed."""
    return [(len(weights) + 1) * w + 1 for w in weights]


def least(v, S):
    """A good of S whose removal costs v least."""
    return max(goods_of(S), key=lambda g: v(S ^ g))


def rest(v, S):
    """Value of S without its least good."""
    return v(S ^ least(v, S)) if S else v(0)


def need(condition, step):
    if not condition:
        raise MethodError(step)


class Method:
    """a, b, c are value functions on bit masks.  b and c must give every good positive value."""

    def __init__(self, a, b, c, m, eps=0):
        self.a, self.b, self.c, self.m, self.all = a, b, c, m, (1 << m) - 1
        self.eps = Fraction(eps)
        self.rounds, self.seen, self.history = 0, Counter(), []

    # ---- tests ------------------------------------------------------------------------------
    def accepts(self, Y, *others):
        """b holds Y and does not object to any of the other bundles."""
        return all(rest(self.b, S) <= self.b(Y) for S in others)

    def content(self, X, *others):
        """The same for a, up to the factor 1-2 eps."""
        return all((1 - 2 * self.eps) * rest(self.a, S) <= self.a(X) for S in others)

    def critical(self, K):
        return self.a(K) > (1 + self.eps) * self.a(self.A)

    def look(self, *parts):
        """Try the three parts as they lie: c takes a best one, b one they accept, a the third."""
        need(sum(parts) == self.all and parts[0] | parts[1] | parts[2] == self.all, 'partition')
        best, found = max(map(self.c, parts)), None
        for i in range(3):
            for j in range(3):
                if i == j or self.c(parts[i]) != best:
                    continue
                Z, Y, X = parts[i], parts[j], parts[3 - i - j]
                if not self.accepts(Y, X, Z):
                    continue
                if self.content(X, Y, Z):
                    raise Solution((X, Y, Z))
                if self.a(X) > (1 + self.eps / 2) * self.a(self.A):
                    found = ('I1', (X, Y, Z))
                elif X != self.A and X & self.A == self.A:
                    found = found or ('I2', (X, Y, Z))
                elif X == self.A and Z.bit_count() < self.C.bit_count():
                    found = found or ('I3', (X, Y, Z))
        if found:
            raise Better(*found)

    # ---- tools ------------------------------------------------------------------------------
    @staticmethod
    def shrink(S, keep):
        """An inclusion-minimal subset of S with a property that supersets inherit."""
        for g in list(goods_of(S)):
            if keep(S ^ g):
                S ^= g
        return S

    def balance(self, T, T2, p=0, q=0):
        """Lemma 1: move goods between T and T2 until b, comparing p+T with q+T2, accepts both."""
        b, moves = self.b, 0
        while True:
            if T2 and b(p | T) < b(q | (T2 ^ least(b, T2))):
                g = least(b, T2)
            elif T and b(q | T2) < b(p | (T ^ least(b, T))):
                g = least(b, T)
            else:
                need(moves <= self.m * (self.m + 1), 'number of moves')
                return T, T2
            T, T2, moves = T ^ g, T2 ^ g, moves + 1

    def cut(self, K, Y, Z):
        """Lemma 2."""
        need(self.accepts(Y, K) and self.accepts(Z, K), 'Lemma 2')
        P, Q = self.balance(Y, Z)
        self.look(P, Q, K)
        return P, Q

    def third(self, K, X):
        """Lemma 3."""
        Y = self.all ^ K ^ X
        if self.accepts(Y, K):
            self.cut(K, X, Y)
        else:
            self.look(X, Y, K)

    def last(self, K, Y, Z, step):
        """Lemma 4: one of the two partitions improves."""
        self.seen[step] += 1
        need(self.accepts(Y, K, Z) and self.accepts(Z, K) and self.c(Z) >= self.c(K), step)
        self.cut(K, Y, Z)
        self.look(Y, Z, K)
        raise MethodError(step)

    def minimal_critical(self, H):
        return self.shrink(H ^ least(self.a, H), self.critical)

    def balanced_cut(self, D, pool, F):
        """Step 2: pool lies in F and is worth at least D to b."""
        need(self.b(pool) >= self.b(D), 'Step 2')
        L = self.shrink(pool, lambda S: self.b(S) >= self.b(D))
        need(L != F, 'Step 2, L')
        Y = self.all ^ D ^ L
        if not self.accepts(Y, D):
            self.look(Y, L, D)
            raise MethodError('Step 2, partition')
        return self.cut(D, Y, L)

    # ---- one round --------------------------------------------------------------------------
    def start(self):
        """Largest goods first, each to the part poorest for b; then b accepts every part."""
        parts = [0, 0, 0]
        for g in sorted(goods_of(self.all), key=self.b, reverse=True):
            parts[min(range(3), key=lambda i: self.b(parts[i]))] |= g
        return sorted(parts, key=self.c)

    def round(self):
        a, b, c, A, B, C = self.a, self.b, self.c, self.A, self.B, self.C
        # Step 1
        if self.content(A, B, C):
            raise Solution((A, B, C))
        in_C = bool(C) and self.critical(C ^ least(a, C))
        H = C if in_C else B
        D = self.minimal_critical(H)
        W, R = H ^ D, self.all ^ D
        F = R ^ A
        if not in_C and self.accepts(D, A, F):
            self.seen['Case I'] += 1
            if self.content(A, D, F):
                raise Solution((A, D, F))
            D1 = self.minimal_critical(F)
            self.balanced_cut(D1, D, self.all ^ D1 ^ A)
            raise MethodError('Case I')
        # Step 2 (the cut is also Step 3: a solution if one part is good enough for a)
        if in_C:
            self.balanced_cut(D, B, F)
        else:
            self.seen['H = B'] += 1
            self.look(A, D, F)
            self.balanced_cut(D, F ^ least(b, F), F)
        # Step 4
        J = A
        moving = True
        while moving:
            moving = False
            for g in goods_of(F):
                if self.accepts(F ^ g, J | g, D):
                    J, F, moving = J | g, F ^ g, True
                    break
        self.look(J, F, D)
        need(c(J) < c(D) < c(F), '(4.1)')
        for g in goods_of(F):
            if c(F ^ g) > c(D):
                self.look(J | g, F ^ g, D)
                raise MethodError('(4.3)')
        e = least(b, F)
        V = F ^ e
        if J != A:
            self.seen['J > A'] += 1
            for X in (V, D):
                if self.accepts(X, J):
                    self.third(J, X)
            raise MethodError('J = A')
        need(in_C, 'H = C')
        # Step 5
        self.seen['Step 5'] += 1
        T, A1 = self.balance(0, A, V, e)
        need(T and b(T) < b(e), '(5.6)')
        self.look(A1 | e, V | T, D)
        need(max(c(A1 | e), c(V | T)) < c(D), '(5.8)')
        h = least(a, D)
        D0 = D ^ h
        K = D0 | T
        need(self.critical(K), 'K critical')
        # Step 6
        self.look(A, B | h, D0 | W)
        need(c(D0) < c(B) and c(T) < c(e), '(6.3), (6.4)')
        # Step 7
        if e & W:
            if b(h) < b(e):
                self.seen['7a'] += 1
                self.look(K | (W ^ e), A1 | e, B | h)
                raise MethodError('7a')
            self.last(K, A1 | h | (W ^ e), B | e, '7b')
        # Step 8
        if c(h) < c(T):
            self.seen['(8.1)'] += 1
            self.look(D, A1 | W, T | B)
            raise MethodError('(8.1)')
        if b(h) <= b(e):
            self.last(K, A1 | W, B | h, '8a')
        self.last(K, A1 | h, B | W, '8b')

    def run(self, start=None):
        self.A, self.B, self.C = start or self.start()
        while True:
            self.rounds += 1
            self.history.append((self.A, self.B, self.C))
            try:
                self.round()
            except Solution as s:
                return s.args[0]
            except Better as s:
                kind, (self.A, self.B, self.C) = s.args
                self.seen[kind] += 1


# ---- input, literal check, output -----------------------------------------------------------
def whole(values):
    """Clear denominators."""
    values = [Fraction(x) for x in values]
    if any(x < 0 for x in values):
        raise ValueError('values must be nonnegative')
    k = lcm(1, *(x.denominator for x in values))
    return [int(x * k) for x in values]


def verify(first, second, chooser, division, eps=0):
    """The definition, word for word, on lists of goods and the raw values."""
    X, Y, Z = division
    if sorted(X + Y + Z) != list(range(len(first))):
        return False

    def total(v, S):
        return sum(v[g] for g in S)
    if any(total(chooser, Z) < total(chooser, S) for S in (X, Y)):
        return False
    for v, own, others, factor in ((first, X, (Y, Z), 1 - 2 * Fraction(eps)), (second, Y, (X, Z), 1)):
        for S in others:
            for g in S:
                if total(v, own) < factor * total(v, [x for x in S if x != g]):
                    return False
    return True


def divide(first, second, chooser, eps=0):
    """Return (three lists of good numbers, the finished Method)."""
    if not len(first) == len(second) == len(chooser):
        raise ValueError('the three lists must have the same length')
    if not 0 <= Fraction(eps) < Fraction(1, 2):
        raise ValueError('eps must be at least 0 and less than 1/2')
    m = len(first)
    a, b, c = whole(first), with_count(whole(second)), with_count(whole(chooser))
    method = Method(additive(a), additive(b), additive(c), m, eps)
    division = tuple([i for i in range(m) if S >> i & 1] for S in method.run())
    if not verify(*([Fraction(x) for x in v] for v in (first, second, chooser)), division, eps):
        raise MethodError('final check')
    return division, method


def certificate(values, division, names, goods, method, eps=0):
    def total(v, S):
        return sum(v[g] for g in S)
    out = []
    for name, S in zip(names, division):
        out.append(f'{name} receives: ' + (', '.join(goods[g] for g in S) or 'nothing'))
    out.append('')
    X, Y, Z = division
    v = values[2]
    out.append(f'{names[2]} (chooser) finds their own bundle worth {total(v, Z)}; the others '
               f'{total(v, X)} and {total(v, Y)}.  No envy.')
    factor = 1 - 2 * Fraction(eps)
    for k, note in ((0, '' if not eps else f' (up to the factor {factor})'), (1, '')):
        v = values[k]
        out.append(f'{names[k]} finds their own bundle worth {total(v, division[k])}.{note}')
        for j in range(3):
            if j != k:
                S = division[j]
                drop = min(S, key=lambda g: v[g], default=None)
                if drop is None:
                    out.append(f'    {names[j]} has nothing.')
                else:
                    out.append(f'    {names[j]}\'s bundle: {total(v, S)}, and {total(v, S) - v[drop]} '
                               f'without {goods[drop]}, its least valuable item to {names[k]}.')
    out.append('')
    out.append(f'All conditions checked from the numbers given.  Rounds used: {method.rounds}.')
    return '\n'.join(out)


def main(argv=None):
    p = argparse.ArgumentParser(description='Divide indivisible things among three people.')
    p.add_argument('first')
    p.add_argument('second')
    p.add_argument('chooser')
    p.add_argument('--goods', help='comma-separated names of the things')
    p.add_argument('--names', help='comma-separated names of the three people')
    p.add_argument('--eps', default='0', help='relax only the first guarantee by 1-2*eps')
    p.add_argument('--quiet', action='store_true', help='print only the three bundles')
    o = p.parse_args(argv)
    try:
        values = [[Fraction(x) for x in s.split(',')] if s.strip() else []
                  for s in (o.first, o.second, o.chooser)]
        m = len(values[0])
        goods = [s.strip() for s in o.goods.split(',')] if o.goods else [f'item {i + 1}' for i in range(m)]
        names = [s.strip() for s in o.names.split(',')] if o.names else ['First', 'Second', 'Chooser']
        if len(goods) != m or len(names) != 3:
            raise ValueError('wrong number of names')
        eps = Fraction(o.eps)
        division, method = divide(*values, eps)
    except (ValueError, ZeroDivisionError) as error:
        p.error(str(error))
    if o.quiet:
        for S in division:
            print(','.join(goods[g] for g in S))
    else:
        print(certificate(values, division, names, goods, method, eps))
    return 0


if __name__ == '__main__':
    sys.exit(main())
