"""share.py against the literal definition: random, tie-heavy and non-additive people."""
import json
import os
import random
import sys
from collections import Counter
from common import EXAMPLES, HERE, best, divisions, efx, main, need
import share



def additive_profiles(rng, count, seen):
    """Values from tiny ranges (many ties and zeros), equal people, and 1,000-point budgets."""
    most = 0
    for n in range(count):
        m = rng.randint(0, 12)
        top = rng.choice((1, 1, 2, 3, 5, 10, 100, 1000))
        v = [[rng.randint(0, top) for _ in range(m)] for _ in range(3)]
        if n % 7 == 0:
            v[rng.randrange(3)] = list(v[rng.randrange(3)])
        eps = rng.choice((0, 0, 0, '1/100', '1/10', '1/3'))
        division, method = share.divide(*v, eps)
        need(share.verify(*v, division, eps), ('literal check', v, division))
        need(method.rounds <= (sum(v[0]) + 1) * (m + 1) ** 2, ('round bound', v))
        most = max(most, method.rounds)
        seen += method.seen
    return most


def from_every_start(rng, count, seen):
    """Small cases started from every good division, to reach the rare steps."""
    runs = 0
    for _ in range(count):
        m = rng.choice((5, 6))
        top = rng.choice((4, 9, 30, 200))
        v = [[rng.randint(0, top) for _ in range(m)] for _ in range(3)]
        fa, fb, fc = v[0], share.with_count(v[1]), share.with_count(v[2])
        fa, fb, fc = map(share.additive, (fa, fb, fc))
        for p in divisions(m):
            if fc(p[2]) >= max(fc(p[0]), fc(p[1])) and all(
                    share.rest(fb, S) <= fb(p[1]) for S in (p[0], p[2])):
                method = share.Method(fa, fb, fc, m)
                d = method.run(p)
                d = [[g for g in range(m) if S >> g & 1] for S in d]
                need(share.verify(*v, d), ('literal check', v, p))
                seen += method.seen
                runs += 1
    return runs


def rare_cases(seen):
    """Stored profiles and first divisions that lead to the rare steps, with small variations."""
    rng, runs = random.Random(5), 0
    with open(os.path.join(HERE, 'rare_cases.json'), encoding='utf-8') as f:
        stored = json.load(f)
    for step, cases in stored.items():
        for values, first in cases:
            m = len(values[0])
            for copy in range(12):
                v = [list(x) for x in values]
                if copy:
                    v[rng.randrange(3)][rng.randrange(m)] += rng.choice((-1, 1)) 
                    v = [[max(0, w) for w in x] for x in v]
                method = share.Method(share.additive(v[0]), share.additive(share.with_count(v[1])),
                                      share.additive(share.with_count(v[2])), m)
                X, Y, Z = first
                if method.c(Z) < max(method.c(X), method.c(Y)) or not method.accepts(Y, X, Z):
                    need(copy > 0, ('stored case', step))
                    continue
                d = [[g for g in range(m) if S >> g & 1] for S in method.run(tuple(first))]
                need(share.verify(*v, d), ('literal check', v, first))
                need(copy > 0 or method.seen[step] > 0, ('stored case should reach', step))
                seen += method.seen
                runs += 1
    return runs


def orders(rng, count, seen):
    """People described by the five-goods order that no list of values reproduces, relabelled."""
    ranks = EXAMPLES['five_goods_order']['ranks']
    for _ in range(count):
        v = []
        for _ in range(3):
            p = rng.sample(range(5), 5)
            v.append([ranks[sum(1 << p[g] for g in range(5) if S >> g & 1)] for S in range(32)])
        method = share.Method(*(t.__getitem__ for t in v), 5)
        X, Y, Z = method.run()
        need(efx(v[0], X, Y, Z) and efx(v[1], Y, X, Z) and best(v[2], Z, X, Y), ('order', v))
        seen += method.seen


def run():
    scale = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng, seen = random.Random(20261231), Counter()
    n = 60000 * scale
    most = additive_profiles(rng, n, seen)
    print(f'share.py: {n} profiles with 0 to 12 goods, all divisions pass the literal check; '
          f'most rounds {most}')
    n = 700 * scale
    runs = from_every_start(rng, n, seen)
    print(f'share.py: {runs} runs from every good division of {n} small profiles, all pass')
    runs = rare_cases(seen)
    print(f'share.py: {runs} runs from stored divisions that lead to the rare steps, all pass')
    n = 10000 * scale
    orders(rng, n, seen)
    print(f'share.py: {n} profiles of people whose order no list of values reproduces, all pass')
    wanted = ('Case I', 'H = B', 'J > A', '7a', '7b', '(8.1)', '8a', '8b', 'I1', 'I2')
    need(all(seen[k] for k in wanted), 'every step of the method is reached')
    print('steps reached:', ', '.join(f'{k} {seen[k]}' for k in sorted(seen)))


main(run)
