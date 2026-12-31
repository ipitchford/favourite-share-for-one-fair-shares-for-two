# Replay receipt

All runs were made by the producer. They are not an independent reproduction.

| Run | System | Result |
|---|---|---|
| `./verify.sh` and `./verify.sh full`, before packaging | macOS, arm64 | recorded in [`ENVIRONMENT.md`](ENVIRONMENT.md) and [`output/`](output) |
| `./verify.sh full` on the final program files, with a fresh download of the compiled Mathlib library | the same | passed, see [`ENVIRONMENT.md`](ENVIRONMENT.md) |
| `./verify.sh full` on the files unpacked from the release archive, with a fresh download of the compiled Mathlib library | the same | made after the archive was closed and before the release was published; the result is in the release notes on GitHub |
| `./verify.sh` with Python 3.10 and 3.14, and `./verify.sh full` with a fresh download of the compiled Mathlib library | Linux, x86-64, by the automatic check on GitHub | on every push |
