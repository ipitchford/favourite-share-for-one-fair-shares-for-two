"""Shared helpers.  Bundles are bit masks; `need` works under `python3 -O` too."""
import json
import os
import sys
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
with open(os.path.join(HERE, 'examples.json'), encoding='utf-8') as f:
    EXAMPLES = json.load(f)


class CheckFailed(Exception):
    pass


def need(condition, message):
    if not condition:
        raise CheckFailed(message)


def table(values):
    """Values of all bundles from the values of single goods."""
    return [sum(v for i, v in enumerate(values) if S >> i & 1) for S in range(1 << len(values))]


def size(v):
    return len(v).bit_length() - 1


def divisions(m):
    """All 3^m ways to hand m things to three people."""
    for owner in product(range(3), repeat=m):
        S = [0, 0, 0]
        for g, o in enumerate(owner):
            S[o] |= 1 << g
        yield tuple(S)


def efx(v, own, *others):
    """Literal: own is worth at least any other bundle minus any one of its goods."""
    m = size(v)
    return all(v[own] >= v[S ^ 1 << g] for S in others for g in range(m) if S >> g & 1)


def chore_efx(cost, own, *others):
    m = size(cost)
    return all(cost[own ^ 1 << g] <= cost[S] for S in others for g in range(m) if own >> g & 1)


def best(v, own, *others):
    return all(v[own] >= v[S] for S in others)


def increasing(v):
    m = size(v)
    return v[0] == 0 and all(v[S] < v[S | 1 << g] for S in range(1 << m) for g in range(m)
                             if not S >> g & 1)


def curvature(v, sign):
    """sign=1: submodular.  sign=-1: supermodular."""
    m = size(v)
    return all(sign * (v[S | 1 << g] + v[S | 1 << h] - v[S] - v[S | 1 << g | 1 << h]) >= 0
               for S in range(1 << m) for g in range(m) for h in range(g)
               if not S >> g & 1 and not S >> h & 1)


def submodular_version(ranks):
    n = len(ranks)
    return [2 ** n - 2 ** (n - r) for r in ranks]


def supermodular_version(ranks):
    return [2 ** r - 1 for r in ranks]


def comparative(v):
    """Total and transitive because v is numeric; here: positive goods and cancellation."""
    m = size(v)
    return all(v[0] < v[1 << g] for g in range(m)) and all(
        (v[S] < v[T]) == (v[S & ~T] < v[T & ~S]) for S in range(1 << m) for T in range(1 << m))


def main(f):
    try:
        f()
    except CheckFailed as error:
        print('FAILED:', error)
        sys.exit(1)
