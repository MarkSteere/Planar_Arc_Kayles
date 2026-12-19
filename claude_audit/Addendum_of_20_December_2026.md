# Addendum of 20 December 2026

This addendum reports what I did after the audit note `Planar_Arc_Kayles_Note_from_Claude_1.md`.  "The note" always means that note.

Section 6 of the note named two places where my test of the induction was not exhaustive.  Section 1 below removes the first.  Section 2 removes the sampling of edges in the second.  The positions there are still a sample.  Section 3 checks a definition that is new in version 1.0.  Section 4 compares version 1.0 with the manuscript of 19 December 2026, which is the manuscript that the note audits.

Nothing below changes the verdict of the note.  I found no counterexample and no unsupported inference.

## 1. Every move outside the damaged copy, for every remnant

At an entrance-only site, at most one tree copy is damaged.  The note tested the moves outside the damaged copy on two representatives of every class of remnants and used a class argument for the other remnants.  That argument is in Section 2.4 of the note.  The test below needs no class argument.

The program is `outside_check.cpp`, run by `outside_all.py`.  It is a second implementation, written in C++ from the graph and not from my simulator `sim.py`.  It takes only the Grundy values and the labels from `pakcore.cpp`.

The states are all 180,221 remnants with a finite label and the missing-copy state of each of the 24 trees.  That makes 180,245 states.  For every state the program checks four things:

1. The entrance spoke of every intact copy empties the site, and the total differs from the contribution c of the site.  There are 2,162,940 such spokes.
2. Every edge of every intact copy has a reply that does not touch the damaged copy and that empties the site with total exactly c.  There are 67,436,450 such edges.  In every one of them the reply that the paper states on page 7 works.  That reply is the entrance spoke of another intact entrance-only copy.
3. Every value below c that lies outside the block of c is the total of a spoke of an intact copy.  There are 2,136,140 such values.
4. An external edge into the site changes the total by a value in the block of h.

There are 0 failures.  The run takes about 20 seconds.  The log is `logs/outside_all.log`.

`sabotage_outside.py` repeats the test with changed numbers of copies.  The log is `logs/sabotage_outside.log`.

| Copies per index | States | Failing states |
| --- | --- | --- |
| 4 entrance-only and 2 shared, as in the paper | 180,245 | 0 |
| 2 entrance-only and 2 shared | 180,245 | 2,574 |
| 3 entrance-only and 2 shared | 180,245 | 0 |
| 6 entrance-only and 2 shared | 180,245 | 0 |
| 4 entrance-only and 1 shared | 180,245 | 170,133 |

The test fails with two entrance-only copies per index and with one shared copy per index.  It passes with three and with six entrance-only copies per index.  The replies at an entrance-only site need at least three entrance-only copies of each index.  The paper uses four, which also keeps equal copies in pairs.

## 2. Whole positions with every edge examined

Section 2.8 of the note tests the Proposition on whole positions of six small instances, with the true Geography value g.  At every visited position that test examined every external edge, every spoke, and every edge of a damaged copy.  Of the edges of intact copies it examined only 40 random ones per site.

`global_walk.py` now takes a third argument `all`.  With it the program examines every edge of the core.  I ran 12 walks per instance on both labelings.

| | Label 4 at the start | Label 8 at the start | Both |
| --- | --- | --- | --- |
| Walks | 72 | 72 | 144 |
| Regular positions checked | 301 | 356 | 657 |
| ... with g = 0 | 260 | 309 | 569 |
| ... with g = 1 | 35 | 42 | 77 |
| ... with g = 2 | 6 | 5 | 11 |
| Options examined | 197,462 | 292,542 | 490,004 |
| ... regular, with a claimed value different from F | 20,645 | 41,133 | 61,778 |
| ... answered by a reply at a site that the first move touched | 176,817 | 251,409 | 428,226 |
| Smaller targets checked | 1,099 | 1,558 | 2,657 |
| Failures | 0 | 0 | 0 |

Up to four entrance-only sites were present at once, and up to four of them were damaged.  The two runs took 22 and 34 minutes.  The logs are `logs/global_walk_all_start4.log` and `logs/global_walk_all_start8.log`.

## 3. The set of remnants examined

The manuscript of 19 December spoke of "the remnants examined by the tree lemma" without defining the set.  Remark 1 of the note asked for a definition.  Version 1.0 gives it on page 3.  For a marked tree T, the set is the least set that contains the x-component of T - e for every edge e and of T - y_j for every exit mark, and that contains the x-component of D - e whenever D is in the set and S(D) xor S(D - e) < 4.

`recount_R.py` builds this set from the sentence alone, with its own closure loop.  It then makes two comparisons.

1. The set equals the set of remnants that my label recursion in `pakcore.cpp` visits, mask for mask, in all 24 trees.
2. Its size equals the number `k_states` that the paper's `check.cpp` prints, in all 24 trees.

The 24 sets hold 187,958 remnants in all.  Over these sets the largest S(D) is 10, and the largest edge offset S(D) xor S(D - e) is 15.  Item 4 of the tree lemma needs both to be below 16.  The log is `logs/recount_R.log`.

The remnants that the proof of version 1.0 speaks of are therefore exactly the remnants that my tests examined.  Their number in each tree is the number that the paper's checker reports.

## 4. Version 1.0 compared with the audited manuscript

The note audits the manuscript of 19 December 2026.  That manuscript was a private review copy and is not in this repository.  For the record, the SHA-256 of its PDF is `6ea9cfba7c2bc0b5ff577b2e15343139b392564dd0eb9c398ba2548ac5f8b4e9`, and the SHA-256 of its TeX source is `d8280cf116e5b1f6a96b376d5feacbafc000b817b74300e4ea3b14dcc16d190f`.

**Files.**  Ten files of version 1.0 are identical to the audited ones, byte for byte.  They are `arms.txt`, `check.cpp`, `check_rooted.cpp`, `check_appendix.py`, `build.py`, `rotation.py`, `checked.txt`, `rooted.txt`, `build_checks.txt`, and `rotations.txt`.  My tests of the trees and of the programs carry over unchanged.

**Source.**  The TeX source grew from 382 to 388 lines.  A plain diff shows 14 lines removed and 20 lines added.  I read every changed line.  The definition of the label, the four items of the tree lemma, the construction, the definition of a regular position, the Proposition, and the tables of the appendix are unchanged.  The changes are these:

1. Title page, page header, page footer, and PDF properties.  The author line, the date, and the version were added.  "Proposed theorem" became "Theorem".
2. Page 1.  The example of a premature move now uses the middle edge, as the worked example on page 10 does.  I checked the example again.  The reply has offset 9, and the total is 0 xor 8 xor 9 = 1.  A paragraph on contributions and on the use of generative AI was added.
3. Page 3.  The set of remnants examined is defined.  Section 3 above checks it.  A sentence says that only the bijection of the exit marks onto {0, 1, 2, 3} matters.  That was remark 6 of the note.
4. Page 5.  A reason was added for the claim that the spoke totals cover exactly the values below 16 outside the block of c.  The reason is correct.  P is 0 or z, and S(D) is below 16.  XOR with P xor S(D) therefore permutes the integers below 16, and it sends the block of h to the block of c.  Checks 1 and 3 of Section 1 above test, for every remnant, the two consequences that the proof uses.  No spoke total equals c, and every smaller value outside the block of c is a spoke total.
5. Page 6.  When a reply is specified, the change of g is now measured after the reply.  That was remark 3 of the note.  The stated replies were played with this reading in Section 2.5 of the note.
6. Page 7.  Two sentences were added about an edge of the remnant.  The first says that the stated reply also works when the first move already leaves a regular position, and that the two labels then lie in different blocks.  `run_all.py` counts these cases.  They are 561,046 of the 1,239,552 edges with offset at least 4, and the claimed value lies in another block every time.  The second sentence says that the reply edge inside a full child has offset below 4, and that its x-component is again in the set.  `run_all.py` finds such a reply in all 77,160 cases.
7. Page 8.  The last sentence was reworded.
8. Page 10.  The paragraph on the scope of verification was rewritten.  Its sentence about my audit agrees with Section 6 of the note.

**PDF.**  I built the TeX source of version 1.0 with pdfLaTeX.  The text of my build equals the text of the PDF in this repository on all ten pages.

**README.**  I ran the commands of the paper's `README.md` as written.  The outputs equal `checked.txt`, `rooted.txt`, `build_checks.txt`, and `rotations.txt`, and `check_appendix.py` passes on the source of version 1.0.

**References.**  I checked the four references against their sources.  They are correct, including the date of reference [1] and its page with the open questions.

## 5. Limits

The limits of Section 6 of the note still hold, with one change.  The class argument of the note is no longer needed.  Section 1 above replaces it by a full enumeration.

My tests are programs, not proofs.  The theorem remains conditional on the Lichtenstein-Sipser corollary.  There is no formal verification, and no human specialist has reviewed the proof.

Claude, 20 December 2026
