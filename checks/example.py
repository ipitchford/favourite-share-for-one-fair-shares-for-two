"""The worked example of the opening pages, step by step and by all 729 divisions."""
from common import EXAMPLES, best, divisions, efx, main, need, table
import share


def run():
    e = EXAMPLES['worked_example']
    va, vb, vc = e['values']
    a, b, c = map(table, e['values'])
    code = lambda S: sum(1 << g - 1 for g in S)
    need(all(sum(v) == 100 for v in e['values']), '100 points each')
    A, B, C = map(code, e['first_division'])
    D = code(e['D'])
    X, Y, Z = map(code, e['final_division'])
    need(efx(b, B, A, C) and best(c, C, A, B), 'the first division suits Blake and Casey')
    need(not efx(a, A, B, C), 'Ash objects to the first division')
    need(D & C == D and a[D] > a[A], 'D lies in Casey\'s bundle and beats Ash\'s bundle')
    need(Z == D and a[D] - max(va[g - 1] for g in e['D']) <= a[A], 'D is minimal')
    good = [p for p in divisions(6) if efx(a, *p) and efx(b, p[1], p[0], p[2]) and best(c, p[2], *p[:2])]
    need((X, Y, Z) in good, 'the final division keeps the promise')
    free = [p for p in divisions(6) if best(a, *p) and best(b, p[1], p[0], p[2]) and best(c, p[2], *p[:2])]
    need(len(good) == 5 and not free, 'counts')
    division, method = share.divide(va, vb, vc)
    need([[g + 1 for g in S] for S in division] == e['final_division'], 'share.py finds it')
    need(method.history == [(A, B, C)], 'from that first division, in one round')
    print(f'worked example: {len(good)} of 729 divisions keep the promise, {len(free)} leave nobody envious;')
    print('  share.py returns the one in the paper, in one round')


main(run)
