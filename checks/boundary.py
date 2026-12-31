"""Where the promise fails: every division of every printed example, from the definitions."""
from common import (EXAMPLES, best, chore_efx, comparative, curvature, divisions, efx, increasing,
                    main, need, size, submodular_version, supermodular_version, table)


def helpers_ok(a, b, p):
    return efx(a, p[0], p[1], p[2]) and efx(b, p[1], p[0], p[2])


def one_more(v):
    """Add one thing that matters only between bundles that are otherwise equal in value."""
    n = len(v)
    return [2 * v[S % n] + (S >= n) for S in range(2 * n)]


def none_keeps(a, b, c, label):
    """Count divisions EFX for a and b; none may have a contented chooser."""
    both = plain = 0
    for p in divisions(size(a)):
        if helpers_ok(a, b, p):
            both += 1
            need(not best(c, p[2], p[0], p[1]), label + ': the promise is kept by ' + str(p))
            plain += efx(c, p[2], p[0], p[1])
    need(plain > 0, label + ': plain EFX should have a solution')
    return both, plain


def run():
    e = EXAMPLES['six_goods']
    a, b, ranks = table(e['a']), table(e['b']), e['chooser_ranks']
    need(sorted(ranks) == list(range(64)), 'six goods: ranks')
    for name, c, sign in (('submodular', submodular_version(ranks), 1),
                          ('supermodular', supermodular_version(ranks), -1)):
        need(increasing(c) and curvature(c, sign), 'six goods: ' + name)
        n = none_keeps(a, b, c, 'six goods')
        print(f'six goods, {name} chooser: {n[0]} of 729 divisions are EFX for the other two, '
              f'the chooser envies in all; {n[1]} are EFX for all three')
    none_keeps(one_more(a), one_more(b), one_more(ranks), 'six goods and one more')
    slots = [p for p in divisions(6) if all(
        helpers_ok(a, b, q) or helpers_ok(a, b, (q[1], q[0], q[2]))
        for q in (p, (p[1], p[2], p[0]), (p[2], p[0], p[1])))]
    need(not slots, 'six goods: a fixed partition')
    print('six goods: no partition leaves all three parts free for the chooser')

    e = EXAMPLES['seven_goods']
    c = table(e['chooser'])
    for name, f, sign in (('submodular', submodular_version, 1),
                          ('supermodular', supermodular_version, -1)):
        a, b = f(e['a_ranks']), f(e['b_ranks'])
        need(all(increasing(v) and curvature(v, sign) for v in (a, b)), 'seven goods: ' + name)
        n = none_keeps(a, b, c, 'seven goods')
        print(f'seven goods, {name} pair, additive chooser: {n[0]} of 2187 divisions are EFX for the '
              f'pair, the chooser envies in all; {n[1]} are EFX for all three')
    none_keeps(one_more(e['a_ranks']), one_more(e['b_ranks']), one_more(c), 'seven goods and one more')

    e = EXAMPLES['four_goods_priority']
    u, s, t = (table(e[k]) for k in ('first', 'second', 'third'))
    for k in range(2):
        kept = eased = 0
        for U, S, T in divisions(4 + k):
            if best(u, U, S, T) and efx(s, S, U, T) and efx(t, T, U, S):
                eased += 1
                kept += s[S] >= s[T]
        need(kept == 0 and eased > 0, 'four goods')
        if k == 0:
            print(f'four goods, strict order of priority: 0 of 81 divisions; {eased} if the second '
                  'person is only promised EFX')
        u, s, t = map(one_more, (u, s, t))

    e = EXAMPLES['eight_chores']
    a, b, c = (table(e[k]) for k in ('a', 'b', 'chooser'))
    n = [0, 0]
    for X, Y, Z in divisions(8):
        if chore_efx(a, X, Y, Z) and chore_efx(b, Y, X, Z) and chore_efx(c, Z, X, Y):
            n[0] += 1
            n[1] += c[Z] <= min(c[X], c[Y])
    need(n == [36, 0], 'eight chores')
    print(f'eight chores: {n[0]} of 6561 divisions are EFX for all three, none leaves the chooser '
          'without envy')

    r = EXAMPLES['five_goods_order']['ranks']
    need(sorted(r) == list(range(32)) and comparative(r), 'five goods: comparative order')
    code = lambda *S: sum(1 << g - 1 for g in S)
    left, right = ((4,), (2, 3), (1, 5), (1, 3, 4)), ((1, 3), (1, 4), (3, 4), (2, 5))
    need(all(r[code(*S)] < r[code(*T)] for S, T in zip(left, right)), 'five goods: comparisons')
    need(sorted(sum(left, ())) == sorted(sum(right, ())), 'five goods: the sums agree')
    print('five goods: a comparative order that no list of values reproduces')


main(run)
