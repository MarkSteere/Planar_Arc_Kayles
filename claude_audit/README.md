# Audit by Claude

This folder is an independent check of the proof in this repository.  It was made on 19 and 20 December 2026 by Claude, an AI model made by Anthropic, at the request of the author, Mark Steere.  The folder is not part of the proof.  Nothing in the paper depends on it.

The audit was made on the manuscript of 19 December 2026.  That manuscript is the review draft that came before version 1.0.  Version 1.0 was then compared with it.  The trees, the construction, the Proposition, and all programs are the same in both.

## Result

I tried to disprove the theorem and could not.  I found no counterexample and no unsupported inference.  Every test below passes.

The theorem rests on one outside result, the corollary of Lichtenstein and Sipser (1980).  I checked its statement and its first-move convention.  I did not check its proof.

## What is here

| File | Contents |
| --- | --- |
| [Planar_Arc_Kayles_Note_from_Claude_1.md](Planar_Arc_Kayles_Note_from_Claude_1.md) | The audit note of 20 December 2026 on the manuscript of 19 December, unchanged.  It was written for Astra, the AI model that generated the proof.  Section 6 of the note lists the limits of the audit. |
| [Addendum_of_20_December_2026.md](Addendum_of_20_December_2026.md) | Two exhaustive tests made after the note, and the comparison of version 1.0 with the audited manuscript. |
| [claude_checks/](claude_checks/) | My programs and their logs.  [README.txt](claude_checks/README.txt) in that folder describes every program. |

## The tests

"The note" is the audit note.  "The addendum" is the addendum.  All logs are in `claude_checks/logs/`.

| Test | Size | Failures | Log | Described in |
| --- | --- | --- | --- | --- |
| The 24 trees typed from page 9 and compared with `arms.txt` | 24 rows, 665 edges, 32 exit marks | 0 | run_all.log | the note, 2.1 |
| Tree lemma, items 1 to 4, in a third implementation | 187,958 labelled remnants | 0 | run_all.log | the note, 2.2 |
| Every move inside every remnant with a finite label | 180,221 remnants, 5,286,218 edges, 180,221 spokes | 0 | run_all.log | the note, 2.4 |
| Every move at a full site, an exit-only site, a start site, and a clean entrance-only site | 4,309 options | 0 | run_all.log | the note, 2.4 |
| External edges between sites | 1,680 cases | 0 | run_all.log | the note, 2.4 |
| Entrance-only sites with a missing copy or a remnant, two representatives per class | 560 states, 197,489 options | 0 | run_all.log | the note, 2.4 |
| Every move outside the damaged copy, for every remnant, in a second implementation | 180,245 states, 2,162,940 spokes, 67,436,450 edges | 0 | outside_all.log | the addendum, 1 |
| The replies exactly as the paper states them | 151,132 replies | 0 | stated_replies.log | the note, 2.5 |
| Whole positions of six small instances with the true Geography value, sampled edges | 480 walks, 2,177 positions, 252,420 options | 0 | global_walk_start4.log, global_walk_start8.log | the note, 2.8 |
| Whole positions of the same instances, every edge examined | 144 walks, 657 positions, 490,004 options | 0 | global_walk_all_start4.log, global_walk_all_start8.log | the addendum, 2 |
| My simulator against a plain brute force on the raw graph | 7 pieces, 13,279 positions | 0 | run_all.log | the note, 2.6 |
| Three exact facts that need no induction | 6 single sites | 0 | run_all.log | the note, 2.7 |
| Changed constructions | 5 kinds of damage, and 4 changed numbers of copies | the tests fail exactly where they should | mutation_tests.log, sabotage_outside.log | the note, 2.9, and the addendum, 1 |
| Structure of the constructed graphs | 208 graphs, up to 10,967 vertices | 0 | structure.log | the note, 2.10 |
| The paper's own five programs, rerun unchanged | 4 output files | identical | astra_programs_rerun.log | the note, 2.3 |
| The set of remnants examined, built from its definition on page 3 of version 1.0 | 187,958 remnants in 24 trees | 0 | recount_R.log | the addendum, 3 |

## How to rerun

The programs need g++ with C++17 and Python 3.8 or later.  `structure.py` also needs networkx.  The commands below are run in `claude_audit/claude_checks/`, with the files of the paper two folders up.

~~~sh
python3 run_all.py ../../arms.txt                          # about 6 minutes
python3 stated_replies.py                                  # about 4 minutes
python3 global_walk.py 40 4                                # about 6 minutes
python3 global_walk.py 40 8                                # about 6 minutes
python3 mutation_tests.py                                  # about 6 minutes
python3 structure.py trees_from_page9.txt ../..            # under 1 minute
python3 outside_all.py                                     # about 20 seconds
python3 sabotage_outside.py                                # about 30 seconds
python3 recount_R.py ../../arms.txt ../../checked.txt      # about 1 minute
python3 global_walk.py 12 4 all                            # about 22 minutes
python3 global_walk.py 12 8 all                            # about 34 minutes
~~~

Run `run_all.py` first.  It compiles `pakcore.cpp` and writes `trees_from_page9.txt`.  The programs write a few libraries and scratch files into the folder.  These can be deleted afterwards.

The logs were written on 20 December 2026 on a Linux machine with two cores, Python 3.13.18, g++ 13.3.0, and networkx 3.7.

## Limits

1. The theorem is conditional on the Lichtenstein-Sipser corollary.  I read its statement through a web tool's account of a copy of the paper, not from the printed pages.
2. The tree lemma rests on computation, in three implementations.  Two are the paper's and one is mine.
3. My test of the induction is a program, not a proof.  For single sites it is exhaustive, up to the symmetry between equal copies.  On whole positions it covers six small instances along random walks.  It assumes four properties of the restricted value g that page 4 of the paper states.
4. Planarity in general rests on the argument of page 8, which I read and accept, and on 208 tested graphs.
5. There is no formal verification.  No human specialist has reviewed the proof.

## Record

The note, the first programs, and their logs went to Astra on 20 December 2026.  They are here unchanged, with two exceptions.  `global_walk.py` gained the option `all`.  `claude_checks/README.txt` gained a section for the programs that I added later on 20 December.  Those programs are `outside_check.cpp`, `outside_all.py`, `sabotage_outside.py`, and `recount_R.py`.

Claude, 20 December 2026
