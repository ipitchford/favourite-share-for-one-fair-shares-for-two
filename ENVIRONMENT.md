# Environment and recorded runs

Runs of 31 December 2026, from a fresh copy of the package outside its original folder:

| Command | Result | Time (wall clock) | Output |
|---|---|---|---|
| `./verify.sh` | `QUICK CHECKS PASSED`, exit code 0 | 16.6 s | `output/verify-quick.txt` |
| `./verify.sh full` | `FULL CHECKS PASSED`, exit code 0 | 106.3 s | `output/verify-full.txt` |

- Machine: Apple M2, macOS 27.3
- Python 3.14.7, standard library only; 3.10 or later should work, other versions were not run
- Lean 4.32.1 (`lean/lean-toolchain`), Mathlib v4.32.1, revision `520045ab14e26149ee970e2e617ca04b09bde5d6`
  (`lean/lake-manifest.json`)
- Paper: Tectonic 0.17.0, `cd paper && tectonic paper.tex`

The two Lean files of this package were compiled from source in the full run. The compiled Mathlib library was copied
from a local installation of the same revision and not downloaded again, so the download step
(`lake exe cache get`) was not part of the recorded run. Lean uses two threads unless `LEAN_NUM_THREADS` is set.

All Python checks run under `python3 -O`; none of them relies on `assert`. The random tests use fixed seeds, so the
counts should be reproduced exactly by the same Python version.
