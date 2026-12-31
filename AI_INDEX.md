# Index for automated readers

Result: for three agents with comparative (cancellative) orders over finitely many indivisible goods, a complete
allocation exists in which a prescribed agent is envy-free and the other two are EFX (deletion of any good,
including goods of zero value). Additive nonnegative valuations are a special case.

| Claim | Status | Where |
|---|---|---|
| Theorem 1, Corollary 2 | proved in the paper and in Lean 4 | `paper/paper.tex` sections 3-4; `lean/Orders.lean`: `EFXOrders.comparative`, `additive`, `compatible`, `monotone_of_additive` |
| Theorem 3: at most (N+1)(m+1)^2 rounds exact; (J+1)(m+1)^2 with factor 1-2 eps for one agent | proved in the paper; program tested; not in Lean | section 5; `share.py`; `checks/method.py` |
| Theorem 4: failures at 6 goods, 7 goods, 4 goods (priority), 8 chores | exact enumeration and Lean at the stated sizes; larger sizes proved in the paper | section 6; `checks/boundary.py`; `lean/Boundary.lean` |
| Six is the smallest number in Theorem 4(a) | in public notes by others; strict comparative orders re-examined | `checks/threshold.py` |
| Seven is the smallest number in Theorem 4(b) | not claimed | |
| Exactly one inconsistent agent besides the chooser; exact polynomial time; four agents | open here | section 8 |

Not claimed: priority over unpublished or unread work; envy-freeness in expectation; strategy-proofness; efficiency.

Entry points: `./verify.sh`, `./verify.sh full`, `python3 share.py --help`.
Data: `checks/examples.json` (goods numbered from 1; ranks indexed by bit mask, good i contributes 2^(i-1)).
In the Lean files goods are numbered from 0.
Licence: CC0 1.0.

## Identity, status and files

Version 0.1.0-candidate, doi:[10.5281/zenodo.25838677](https://doi.org/10.5281/zenodo.25838677) (all versions: doi:[10.5281/zenodo.25838676](https://doi.org/10.5281/zenodo.25838676)); repository https://github.com/ipitchford/favourite-share-for-one-fair-shares-for-two; author: Anonymous (Evidence Press). Unrefereed candidate. The proofs, the paper and the programs were prepared with extensive use of AI systems. Theorem 1 and Corollary 2 are checked by Lean; the other proofs and the programs were checked by separate AI-assisted review and recomputation. No review by a human specialist is recorded, and the paper has not been peer reviewed.

| File | Content |
|---|---|
| [`paper/paper.pdf`](paper/paper.pdf), [`paper/paper.tex`](paper/paper.tex) | the paper, 17 pages, and its source |
| [`share.py`](share.py) | the method |
| [`checks/`](checks), [`verify.sh`](verify.sh) | Python checks and the entry point |
| [`lean/Orders.lean`](lean/Orders.lean), [`lean/Boundary.lean`](lean/Boundary.lean), [`lean/Check.lean`](lean/Check.lean), [`lean/MustFail.lean`](lean/MustFail.lean) | theorem; examples; restatement and axioms; statements that must be rejected |
| [`output/`](output), [`ENVIRONMENT.md`](ENVIRONMENT.md), [`REPLAY_RECEIPT.md`](REPLAY_RECEIPT.md) | recorded output, versions, runs |
| [`ASSURANCE.md`](ASSURANCE.md), [`CLAIMS.json`](CLAIMS.json) | what rests on what; claims and what is not claimed |
| [`RESEARCH_GATES.json`](RESEARCH_GATES.json), [`search-record.md`](search-record.md) | comparison with earlier work; queries |
| [`PROVENANCE.md`](PROVENANCE.md), [`LICENSE`](LICENSE), [`licences/FONTS.txt`](licences/FONTS.txt) | provenance; CC0-1.0 for everything; font licences |
| [`CITATION.cff`](CITATION.cff), [`.zenodo.json`](.zenodo.json), [`.github/workflows/verify.yml`](.github/workflows/verify.yml), [`SHA256SUMS`](SHA256SUMS) | citation, archive metadata, automatic checks on Linux, digests |
