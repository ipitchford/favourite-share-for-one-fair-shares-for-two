"""Controls: each part asks for something false.  The script must report every failure and exit 1."""
import random
import sys
from common import EXAMPLES, best, efx, submodular_version, table
import share

failures = []

# 1. A shortcut without repairs: keep the first division that suits the second person and the chooser.
rng, bad = random.Random(7), 0
for _ in range(2000):
    v = [[rng.randint(0, 20) for _ in range(7)] for _ in range(3)]
    b, c = share.with_count(v[1]), share.with_count(v[2])
    d = share.Method(share.additive(v[0]), share.additive(b), share.additive(c), 7).start()
    bad += not share.verify(*v, [[g for g in range(7) if S >> g & 1] for S in d])
if bad:
    failures.append(f'shortcut without repairs: {bad} of 2000 divisions rejected')

# 2. A tampered answer: one thing handed to somebody else.
e = EXAMPLES['worked_example']
X, Y, Z = ([g - 1 for g in S] for S in e['final_division'])
if not share.verify(*e['values'], (X + Z, Y, [])):
    failures.append('tampered worked example rejected')

# 3. The method run on people outside the theorem, where no division exists.
s, t = EXAMPLES['six_goods'], EXAMPLES['seven_goods']
for name, m, v in (
        ('six goods, submodular chooser', 6,
         (table(s['a']), table(s['b']), submodular_version(s['chooser_ranks']))),
        ('seven goods, submodular pair', 7,
         (submodular_version(t['a_ranks']), submodular_version(t['b_ranks']), table(t['chooser'])))):
    try:
        X, Y, Z = share.Method(*(x.__getitem__ for x in v), m).run()
        if not (efx(v[0], X, Y, Z) and efx(v[1], Y, X, Z) and best(v[2], Z, X, Y)):
            failures.append(name + ': wrong division rejected')
    except share.MethodError as error:
        failures.append(f'{name}: the method stops at step {error}')

for line in failures:
    print('control fails as it should:', line)
sys.exit(1 if len(failures) == 4 else 0)
