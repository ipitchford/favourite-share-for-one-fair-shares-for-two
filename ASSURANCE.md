# Assurance

Status: unrefereed research candidate. AI-assisted. Not peer reviewed.

## What rests on what

| Result (numbering of the paper) | Kind of argument |
|---|---|
| Theorem 1 and Corollary 2, any number of goods | written proof, and **checked in Lean 4** with Mathlib (`lean/Orders.lean`; restated in elementary terms in `lean/Check.lean`) |
| Theorem 3: the method and its bound on the number of rounds | written proof; **not in Lean**. `share.py` checks each of its answers against the definition; `checks/method.py` tests it on random, tie-heavy, non-additive and rare cases |
| Theorem 4 at the printed sizes (6, 7 and 4 goods, 8 chores) | **checked in Lean 4** (`lean/Boundary.lean`), and by enumeration in `checks/boundary.py` |
| Theorem 4 for all larger numbers | written proof; **not in Lean** |
| Six and four are the smallest numbers in Theorem 4 (a) and (c) | six: public notes by others, and our own examination of strict comparative orders on five goods by `checks/threshold.py`; four: a short argument in the paper; **not in Lean** |
| Chores: the promise holds for up to seven | a computer search in the earlier release [10.5281/zenodo.23234193](https://doi.org/10.5281/zenodo.23234193), not repeated here; the case of seven has no independent certificate |
| Counts of divisions quoted in the paper | ordinary programs |

The Lean proofs use the axioms `propext`, `Classical.choice` and `Quot.sound` and no others. They rest on the correctness of Lean's kernel, and on the statements in `lean/Check.lean` saying what the paper says. A reader can compare the two in a few minutes.

## Review record

The proofs, the paper and the programs were prepared with extensive use of AI systems. Theorem 1 and Corollary 2 are checked by Lean; the other proofs and the programs were checked by separate AI-assisted review and recomputation. No review by a human specialist is recorded, and the paper has not been peer reviewed. The separate checks belong to the production of the work. They are not an external review and not an independent reproduction.

## Limits of the result

Three people only. Honest reports are assumed. Envy of a single prized thing may remain. There is no money and no sharing of a single thing. Efficiency is not promised. Exact polynomial time is open, and so is the case in which exactly one person other than the chooser is inconsistent.

## Prior art

We found no earlier statement of the main theorem in the literature and public repositories searched up to 31 December 2026. One record of 27 December 2026 remains unread: its files are restricted, and its title, “Complete EFX allocations with one free agent, and for four agents and 11 goods”, could describe a related result. Section 7 of the paper compares the results with earlier work, [`RESEARCH_GATES.json`](RESEARCH_GATES.json) gives the comparison claim by claim, and [`search-record.md`](search-record.md) lists the queries. A search of limited scope is not proof of absence.

## Runs

See [`REPLAY_RECEIPT.md`](REPLAY_RECEIPT.md). The automatic check on GitHub runs both modes on Linux, with a fresh download of the compiled Mathlib library.
