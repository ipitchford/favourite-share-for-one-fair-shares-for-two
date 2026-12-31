"""Up to five goods the two other people may be any strict comparative orders, and the chooser
anything at all: one partition leaves all three parts free.  Every pair of orders is examined.

The orders on m goods are listed completely: an order on m goods is a merge of the order S on the
first m-1 goods with the same order S+g, and all merges that respect cancellation are followed.
"""
from functools import lru_cache
from itertools import permutations
from common import divisions, main, need


def extensions(order, m):
    """All comparative orders on m goods that extend `order` (a list of the bundles of m-1 goods,
    worst first) and in which the new good is better than each earlier single good."""
    g, n = 1 << m - 1, len(order)
    out = []

    def merge(i, j, sign, line):
        # line: bundles placed so far; next is order[i] or order[j]+g
        if i == n and j == n:
            out.append(tuple(line))
            return
        for new in (0, 1):
            if (j if new else i) == n:
                continue
            # the placed bundle comes before every unplaced bundle of the other chain
            known, fits = dict(sign), True
            S = order[j if new else i]
            for T in order[i if new else j:]:
                low, high = (T, S) if new else (S, T)      # low without g, high with g
                key = (low & ~high, high & ~low)
                if known.setdefault(key, new) != new:
                    fits = False
                    break
            if fits:
                merge(i + (not new), j + new, known, line + [S | g if new else S])

    merge(0, 0, {}, [])
    position = [{S: k for k, S in enumerate(o)} for o in out]
    return [o for o, p in zip(out, position) if m == 1 or p[g >> 1] < p[g]
            if p[0] == 0]


def signature(order, parts):
    """For each partition: which parts the person accepts."""
    rank = [0] * len(order)
    for k, S in enumerate(order):
        rank[S] = k
    drop = [max((rank[S ^ 1 << g] for g in range(8) if S >> g & 1), default=0) for S in range(len(order))]
    two = [0, 0, 0]            # bit sets of partitions: exactly the parts other than i accepted
    many = 0                   # at least two accepted
    for k, p in enumerate(parts):
        d = [drop[S] for S in p]
        ok = [rank[p[i]] >= max(d[i - 1], d[i - 2]) for i in range(3)]
        if sum(ok) >= 2:
            many |= 1 << k
            if sum(ok) == 2:
                two[ok.index(False)] |= 1 << k
    return (many, *two)


def relabel(order, perm):
    @lru_cache(None)
    def move(S):
        return sum(1 << perm[g] for g in range(len(perm)) if S >> g & 1)
    return tuple(move(S) for S in order)


def run():
    known = [None, 1, 1, 2, 14, 546]          # orders with good 1 < good 2 < ...
    current = [(0,)]
    for m in range(1, 6):
        current = [o for old in current for o in extensions(old, m)]
        need(len(set(current)) == len(current) == known[m], f'number of orders for {m} goods')
        parts = sorted({tuple(sorted(p)) for p in divisions(m)})
        first = [signature(o, parts) for o in current]
        second = [signature(relabel(o, p), parts) for o in current for p in permutations(range(m))]
        distinct = {}
        for s in second:
            distinct[s] = distinct.get(s, 0) + 1
        pairs, fewest = 0, len(parts)
        for a in first:
            for b, times in distinct.items():
                # all three parts are free iff each accepts two or more and together all three
                free = a[0] & b[0] & ~(a[1] & b[1] | a[2] & b[2] | a[3] & b[3])
                need(free, f'{m} goods: a pair of orders without a free partition')
                fewest = min(fewest, free.bit_count())
                pairs += times
        print(f'{m} goods: {len(first)} orders up to renaming, {pairs} pairs, each with at least '
              f'{fewest} partition(s) free in all three parts', flush=True)


main(run)
