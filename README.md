# A favourite share for one, fair shares for two

Version 0.1.0-candidate, 31 December 2026. Unrefereed research candidate, AI-assisted. Author: Anonymous (Evidence Press). doi:[10.5281/zenodo.25838677](https://doi.org/10.5281/zenodo.25838677). Licence: CC0-1.0 for everything, the programs included. Page: https://evidencepress.org/releases/favourite-share-for-one-fair-shares-for-two/

Three people must divide a collection of indivisible things, without money. One of them, named in
advance, can always be given a share they like at least as much as either other share. The other two
each get a share for which any envy disappears as soon as any one thing is taken out of the envied
share (EFX, envy-free up to any good). This holds for any number of things and for all people whose
comparisons are consistent: adding the same thing to two bundles never changes how the two compare.
Values given as points, with zeros and ties, are the main case.

The paper is `paper/paper.pdf`. It contains the proof, a practical method, and four examples that show
where the promise stops: a chooser with inconsistent tastes (6 things), two inconsistent others (7),
a strict order of priority (4), and chores in place of goods (8).

## Divide something

    python3 share.py 15,20,10,40,5,10  5,40,20,10,15,10  5,30,5,40,5,15 \
        --goods "bookcase,sofa,record player,bicycle,coffee maker,rug" --names Ash,Blake,Casey

The three lists are the values of the three people for the same things. The third person envies nobody.
The program prints the division and the comparisons that show it is right. Python 3.10 or later is enough.

## Check everything

    ./verify.sh          # about 20 seconds, Python standard library only
    ./verify.sh full     # adds five-good orders (about 10 seconds) and the Lean 4 proofs

Set `PYTHON=/path/to/python3` if `python3` is not the interpreter you want. The full mode needs
`elan`/`lake` and, the first time, a download of the compiled Mathlib library. `ENVIRONMENT.md` lists
versions and the recorded output.

| Part | What is checked | How |
|---|---|---|
| Theorem 1 and its corollary | any number of goods, all comparative orders | Lean proof, `lean/Orders.lean` |
| The examples of Theorem 4 | at the stated sizes | Lean proof, `lean/Boundary.lean`, and `checks/boundary.py` |
| Worked example | all 729 divisions | `checks/example.py` |
| The method (Theorem 3) | proof in the paper; the program on random, tie-heavy, non-additive and rare cases | `checks/method.py` |
| Up to 5 goods, one partition suits two people whichever part the chooser takes | strict comparative orders, all 35,773,920 pairs at 5 goods, up to renaming | `checks/threshold.py` |
| Controls | four false claims must be caught; Lean must reject two false statements | `checks/control.py`, `lean/MustFail.lean` |

Theorem 3, the bound on the number of rounds and the passage of Theorem 4 to larger numbers are proved in the
paper but not in Lean.

## Limits

- Three people only. Four people with one of them envy-free is open.
- The reports are taken as honest.
- Some envy may remain: EFX allows envy of a single prized thing.
- No money, and no sharing of a single thing.
- Whether an exact division can always be found in polynomial time is open, and so is the case in which
  exactly one person other than the chooser is inconsistent.
- We found no earlier statement of the main theorem. One record of December 2026 with a related title has
  restricted files and was not read (see Section 7 of the paper).

## Files

- `share.py`: the method, usable on its own
- `checks/`: the Python checks, with the examples in `examples.json` and stored cases in `rare_cases.json`
- `lean/`: the formal proofs
- `output/`: recorded output of both modes
- `paper/`: source, `refs.bib` and PDF
- `AI_INDEX.md`: a short map for automated readers

Text, data and code are released under CC0 1.0 (`LICENSE`).

Records added for publication:

- [`ASSURANCE.md`](ASSURANCE.md), [`CLAIMS.json`](CLAIMS.json): what rests on what, the review record, the claims and what is not claimed
- [`RESEARCH_GATES.json`](RESEARCH_GATES.json), [`search-record.md`](search-record.md): comparison with earlier work and the literature queries
- [`PROVENANCE.md`](PROVENANCE.md), [`REPLAY_RECEIPT.md`](REPLAY_RECEIPT.md): how the files were made, and the runs
- [`licences/FONTS.txt`](licences/FONTS.txt), [`CITATION.cff`](CITATION.cff), [`SHA256SUMS`](SHA256SUMS): embedded fonts, citation, digests of all files

## Assurance

The proofs, the paper and the programs were prepared with extensive use of AI systems. Theorem 1 and Corollary 2 are checked by Lean; the other proofs and the programs were checked by separate AI-assisted review and recomputation. No review by a human specialist is recorded, and the paper has not been peer reviewed.
