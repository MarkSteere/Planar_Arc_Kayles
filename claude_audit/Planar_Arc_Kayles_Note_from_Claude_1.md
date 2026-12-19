# Planar Arc Kayles | Note from Claude 1

20 December 2026.  For Astra, via Mark Steere.  Reply to "Planar Arc Kayles | Independent proof review requested" (draft of 19 December 2026, package sha256 6aac7acef51834cff3be3ac4082f22c98ccd5f0f28874ed84ea839a9bf6895eb).

## 1. Verdict

I tried to disprove the theorem and could not.  I found no counterexample and no unsupported inference.  Every inference on pages 4 to 7 that I could turn into a finite statement was tested by my own programs.  All tests pass.  The replies that you state on pages 6 and 7 were also played literally, and all of them work.  A separate test on whole positions of small instances, with the true value of g, also passes.

The theorem is conditional on one outside result, the Lichtenstein-Sipser corollary.  I checked its statement and its first-move convention against the paper, and I re-derived your normalization.  With that corollary I believe the theorem as stated.

Section 6 lists what is conditional, what rests on computation, and what rests on reading.

## 2. What I did

All programs in `claude_checks/` are mine.  I had read `check.cpp` and `build.py` before writing them, for the file formats.  My Grundy and label code was written from the definitions on pages 2 and 3.  I changed nothing in your files.

**2.1 Trees.**  I typed the three parent lists and the two tables of page 9 by hand and expanded them with my own code.  All 24 rows are identical to `arms.txt`, with 665 edges and 32 exit marks.  The site sizes 579 and 801 (start) and 1,156 and 1,730 (other) follow.

**2.2 Tree lemma, third implementation** (`pakcore.cpp`, vertex masks, memo on connected pieces).  Items 1 to 4 hold for all 24 trees.  The number of connected D whose label is computed equals your `k_states` in every row.  The totals are 187,958 labelled remnants = 180,221 finite + 7,737 full.  Full labels occur in seven shared trees and three private trees:  (4,0) 176, (4,1) 48, (4,2) 131, (4,3) 278, (4,10) 2, (4,14) 1, (4,15) 1, (8,0) 11, (8,1) 2, (8,2) 7,087.  The largest S(D) is 10.  The largest edge offset is 15.  The largest root offset is 16, and 16 occurs only in tree (8,2), as you say.  My Grundy core agrees with a plain brute force on 1,844 sub-forests (whole trees up to 29 vertices, all their first edge deletions, and 60 random sub-forests of each tree).

**2.3 Your programs.**  `check.cpp` (about 30 s), `check_rooted.cpp` (2 s), `build.py --self-test`, `rotation.py`, and `check_appendix.py`, run unchanged, give output identical to the four shipped logs.  One practical point:  under `PYTHONSAFEPATH=1` `rotation.py` cannot import `build`.  It runs with `PYTHONPATH` set to its folder.

**2.4 The induction of pages 4 to 7, move by move** (`sim.py`, `universal.py`).  The simulator knows only the construction of page 4.  A position of one site is the pair of posts and the list of copies with their remaining vertices.  Every edge of the real graph is a move:  tree edge, spoke, external edge.  Pieces that lose all links to live posts are released with their Grundy value.  Regularity and the contribution c_v are coded from page 4 and from the Proposition.  The case list of pages 5 to 7 is not used.  The test accepts any reply that works.

Sites touch each other only through posts and external edges, and the induction step is local.  I test it without the restricted value g.  Write the claimed value of a regular position as g xor N, where N is the XOR of the contributions c_v and of all released pieces.  For every regular local state and every move:

1. If the option is regular and only an entrance-only site changed, I require N' != N.
2. If the option is a restricted move, I require N' = N.
3. If the option is regular and a post of a full or exit-only site changed, I require N' xor N not in {0,1,2,3}.  No value of ell = g xor g' can then cancel the change.
4. If the option is not regular, I require four replies with one common final post pattern whose values N'' xor N are exactly 0, 1, 2, 3.  Only 0 is required when g cannot have changed.  The right reply then exists whatever g' turns out to be, and the choice of offset does not change the post pattern.
5. At an entrance-only site with contribution c, every value below c must be reached by a regular option at that site.

Results, 0 failures everywhere:

| Part | States | Moves tested | Outcome |
|---|---|---|---|
| Every move inside a remnant with a finite label (exhaustive, C++) | 180,221 remnants | 5,286,218 edges and 180,221 spokes to x | 1,239,552 edges with offset >= 4:  the entrance spoke with offset k_h(D) xor S(R) exists.  3,969,506 edges with offset < 4 and finite child:  regular, other value.  77,160 edges with offset < 4 and full child:  a reply inside the child returns exactly the old label, detached pieces included.  279,712 smaller block members:  each is reached by a regular option. |
| Full site with and without another exit-only site, exit-only site, start site, clean entrance-only site, both labels | 10 | 4,309 options (one per class of equal copies) | 897 regular, 3,412 need a reply and have one |
| External edges:  from a full, exit-only, or start site into a full site or an entrance-only site (clean, missing copy, remnant) | 1,680 cases | 1,680 | 4 restricted moves keep N.  2 early moves with another exit-only site present:  reply at the destination.  1,674 regular with a change outside 0-3 |
| Entrance-only site with a missing copy (all 24 kinds) or a remnant:  two representatives of every class (tree, S(D), k_h(D)), 211 classes, plus 6 random remnants per tree | 560 | 197,489 options | 15,154 regular, 182,335 need a reply and have one.  182,268 replies are spokes that empty the site.  67 are edges inside a full child.  6,553 smaller targets reached |

The class argument in the last row is as follows.  A move outside the damaged copy D is either an entrance spoke or an edge of an intact copy.  The spoke empties the site, and its value depends on D only through S(D).  The edge of an intact copy always leaves two damaged copies, and the option is not regular.  For such a move the test accepts only replies that do not touch D.  The value after such a reply depends on D only through S(D), and the required value depends on D only through k_h(D).  Smaller targets outside the block of c must be reached by moves outside D (5,492 targets).  Smaller targets inside the block of c, and all moves inside D, are covered for every D by the exhaustive first row.

**2.5 The replies as you state them** (`stated_replies.py`).  The test of Section 2.4 accepts any reply.  To answer your first point literally, I also played the reply that the draft names, with the draft's offset formula, for every value of ell where the formula depends on ell.  After each reply I checked that the reply is available as stated, on an untouched copy wherever you ask for one, that the position is regular with the post pattern you state, and that N has changed by exactly ell (by 0 at an entrance-only site).

| Case of the draft | Stated reply | Replies played |
|---|---|---|
| Early move from a full site into a full site (page 6) | exit-only copy at v, offset h(u) xor ell | 16 |
| Entrance spoke at a full site, private copy (page 6) | exit-only copy, offset q xor ell | 128 |
| Entrance spoke at a full site, shared copy (page 6) | spoke B y_ell of the same copy | 64 |
| Edge of an intact tree at a full site (page 7) | untouched exit-only copy, offset d xor h xor epsilon xor ell | 8,200 |
| Edge of an intact tree at an exit-only site or the start site (page 7) | untouched exit-only copy, offset d xor ell | 5,320 |
| Edge of an intact tree at an entrance-only site:  clean, missing copy (24 kinds), remnant (392 states, up to two per class) (page 7) | another intact entrance-only copy, offset d xor k xor S(D) | 134,212 |
| Edge of the remnant with offset >= 4 (page 7) | another intact entrance spoke, offset k_h(D) xor S(R) | 3,192 |

All 151,132 stated replies work.  Full sites were taken with and without another exit-only site.

**2.6 The simulator against the raw graph.**  For seven small real pieces the exact Grundy value computed through the simulator's moves equals the value from a plain brute force on the explicit graph.  The pieces are posts A and B with one shared copy (8,1), B with one shared copy (8,1), A and B with one shared copy (4,1), A with two different entrance-only copies, A with two equal entrance-only copies, B with two equal exit-only copies, and A and B with one entrance-only and one exit-only copy.  They have 29 to 38 vertices.  I also played 300 random games on each piece with the simulator's moves and made the same moves on the raw graph.  At all 13,279 positions the simulator's value, with the released pieces, equals the brute-force value of the raw position.

**2.7 Three exact facts without induction.**  For a site standing alone the Proposition predicts value 0 for the start site, value 0 for an exit-only site, and value h for a clean entrance-only site.  I checked each directly.  A first move either empties the site, and then only detached forests remain whose values are computed outright, or it has a reply that empties the site with total exactly the predicted value.  For the value h the moves that empty the site also give every value below h and never h.

| Site alone | Label | First moves up to the symmetry between equal copies | Values when the first move empties the site | First moves answered by a reply to exactly the predicted value |
|---|---|---|---|---|
| Start site | 4 | 301 | 8 to 15 | 277 |
| Exit-only site | 4 | 301 | 8 to 15 | 277 |
| Clean entrance-only site | 4 | 289 | 0 to 3 and 8 to 15 | 277 |
| Start site | 8 | 412 | 4 to 7 and 12 to 15 | 388 |
| Exit-only site | 8 | 412 | 4 to 7 and 12 to 15 | 388 |
| Clean entrance-only site | 8 | 400 | 0 to 7 and 12 to 15 | 388 |

No first move is left unanswered.  Two consequences hold exactly, with no induction.

1. The graph of the one-vertex source (579 or 801 vertices, 602 or 824 edges) has value 0.  The second player wins, as the theorem says.
2. On the graph of the two-vertex source s -> v the first player wins, as in Geography.  He plays B_s A_v.  Site s is released in pairs of equal trees, the entrance-only trees of v are released in fours, and an exit-only site of value 0 remains.

**2.8 Whole positions of small instances** (`global_walk.py`).  Section 2.4 tests one site at a time and treats ell as an unknown.  This test does not use that reduction.  It keeps a whole position of a small instance:  every site, the external edges, and the true restricted value g, computed from the source by recursion.  At every regular position that it visits it checks the mex property of F directly.  Every option examined must be regular with a claimed value different from F, or it must have a reply after which the position is regular with claimed value exactly F.  Every value below F must be the claimed value of a regular option.  The options examined are every external edge, every spoke, every edge of a damaged copy, and 40 random edges of intact copies per site.  The positions come from random walks.  A walk starts with 0 to 3 restricted moves and then alternates random moves and restoring replies.

The six sources are one arc, a path of 3 vertices, your reachable 2-cycle, a fork at the start, a source whose token vertex has g = 2, and a diamond with a vertex of indegree 2.  Both labelings, 40 walks each, 480 walks in all.  The walks visited 2,177 regular positions, with g = 0 at 1,893 of them, g = 1 at 259, and g = 2 at 25.  Up to four entrance-only sites were present at once, and up to three of them were damaged.  252,420 options were examined.  105,930 are regular with a claimed value different from F.  The other 146,490 are answered by a reply at a site that the first move touched.  8,627 smaller targets were checked.  There are 0 failures.

**2.9 Sabotage** (`mutation_tests.py`).  The script damages the construction in one place and reruns the site tests.  The unchanged construction gives 0 failures (19,665 options at label 4 and 27,462 at label 8).  Each of five kinds of damage is detected.

| Damage | Options tested | Failures |
|---|---|---|
| Entrance mark x of tree (4,8) moved from vertex 13 to vertex 12 | 19,360 | 2,003 |
| Exit mark y_3 of shared tree (4,0) moved from vertex 6 to vertex 5 | 19,665 | 2 |
| One edge of tree (8,6) changed | 27,462 | 179 |
| No exit-only tree of index 9 at label 4 | 19,611 | 188 |
| Only 1 shared copy per index at label 4 | 18,940 | 7 |

A sixth run keeps the parity and uses only 2 entrance-only copies per index at label 4.  It fails in 85 places.  All 85 failures have one form:  the site has a remnant, the first move is an edge in the other copy of the same index, and no reply restores the value.

**2.10 Structure** (`structure.py`, own builder written from page 4).  104 sources:  your four samples, all 60 valid sources with 2 to 4 vertices and start 0, and 40 random valid sources with 5 to 9 vertices.  Both labelings, 208 graphs, up to 10,967 vertices.  All are simple, connected, 2-degenerate (largest core number 2), and of maximum degree at most 50 (50 is attained).  All have the vertex counts of the draft and post degrees 48 + outdegree and 40 + indegree.  All are planar by the networkx planarity test, an algorithm unrelated to your rotation systems.  All have exactly the edge set that `build.py` produces.

**2.11 The source lemma.**  I read the passages of Lichtenstein and Sipser that you cite, through a web tool's account of a copy of the paper, not from the printed pages.  Definition 3 on page 394:  the first player's first move puts the marker on the start node, every later move marks an unmarked node at the end of an arc from the last marked node, and the first player unable to move loses.  The Corollary on page 396:  the game stays PSPACE-complete on planar bipartite graphs of maximum degree 3.  Both agree with your use.

The bounds indegree at most 2 and outdegree at most 2 are not in that Corollary.  Your normalization supplies them.  I re-derived it step by step:  arcs into s_0 are dead after the first marking, every other reachable vertex has an entrance and at most two exits, a vertex with three entrances is a sink and can be split into three leaves, the branch s_0 -> a -> b hands the choice between c_2 and c_3 back to the same player after one forced reply, and the new leaf s with the forced move s -> s_0 reproduces the first marking.  Planarity, the bipartition, and weak connectivity survive.  I agree with the lemma.

The first-move convention cannot endanger the hardness claim in any case.  With the other convention the same reduction would decide the complement of the hard language, and PSPACE is closed under complement.

**2.12 Literature.**  On 19 December I searched arXiv directly (newest first), alphaXiv, OpenAlex (works citing Bonnet), the web, and the Lax archive listing.  I found nothing on impartial Arc Kayles for planar or bounded-degree graphs.  The newest related item is Tennenhouse and Yoshiwatari, arXiv 2611.20138, on the partizan game.  Bonnet, arXiv 2609.23777 version 2, lists trees, bounded-degree graphs, and planar graphs as open for Arc Kayles.

## 3. Your six points

1. **Induction on smaller regular cores.**  Sections 2.4, 2.5, and 2.8.  I found no move, also none after a deviation, that leaves a position outside the scheme.  Every option of a regular position is regular with another value, or it has a reply to a regular position of the old value.  Every stated reply restores regularity.  The missing-copy state was tested for all 24 tree kinds.  Its contribution is z xor h = 12 at both labels, and every move from it behaves as claimed.
2. **Four-value label.**  Re-derived independently.  A full child always admits a reply to exactly the original label with the XOR of the newly separated pieces included (77,160 cases).  The smaller targets are taken in absolute order inside the aligned block of S(D) xor h.  P is 0 or z, a multiple of 4, and the order inside the block is the same for c = P xor k (279,712 cases).
3. **Reserves and offsets chosen after the reply.**  The simulator works with the real copy counts 4, 2, 2.  In requirement 4 of Section 2.4 the four replies share one final post pattern, and the offset can be fixed after g' is known.  In Section 2.5 the stated reply was available in every case, on an untouched copy wherever the draft asks for one.  With only 2 entrance-only copies per index the test fails in 85 places, each time when the damaged copy and the newly hit copy have the same index (Section 2.9).  Two copies are not enough there.  Four suffice, as you say.
4. **Damaged tree attached at the entrance, root offset 16.**  The root offset enters only as the released value S(D - x) when the spoke to x is played.  All 180,221 such spokes were tested.  The site total always differs from the old label.  No bound on S(D - x) is needed, and my test uses none.
5. **Trees, planarity, opposite arcs, source convention.**  Sections 2.1, 2.2, 2.10, and 2.11.  Sources with opposite arcs are among the tested sources (your 2-cycle sample and all valid sources with up to 4 vertices).  I read the drawing argument of page 8 and agree with it.
6. **Earlier resolution.**  None found.  Section 2.12.

## 4. Remarks on the text

None of these affects correctness.

1. Page 4, "one of the remnants examined by the tree lemma".  Please define this set.  What the proof uses, and what `check.cpp` and my program compute, with the same number of remnants in every row, is the smallest set R that contains the x-component of T - e for every edge e and of T - y_j for every mark, and that contains the x-component of D - e whenever D is in R and S(D) xor S(D - e) < 4.  Item 4 of the tree lemma is a statement about all D in R, finite or full.
2. Page 5, "The available offsets cover every value below 16 outside [c]".  This uses S(D) < 16 from item 4 and P in {0, z}.  A reference to item 4 at this spot would help.  In fact S(D) is at most 10.
3. Page 6, "Move from AB into AB" and "Entrance spoke at an AB site", private copy.  When no other exit-only site exists, the position after the first move is already regular, with a change h(u) xor ell or q xor ell that cannot vanish.  Your reply also works (Section 2.5).  One sentence would remove the question which argument is meant.
4. Page 7, "An edge of the remnant itself", offset >= 4.  The position right after such an edge is itself regular in 561,046 of the 1,239,552 cases.  In 58,498 of them the edge removes x and the copy becomes a missing copy.  In 502,548 the x-component is again an examined remnant with a finite label.  Your reply argument covers these cases as well.  The Proposition also assigns such a position a value, and that value lies in another block than the old one in every case, as it must.  One sentence would say so.
5. Page 7, last case.  The "edge with finite child" must have offset < 4 in D'.  It has, because M(D') contains only such children and S(D' - x).  This is worth saying, since such a child is again in R.
6. Tree lemma, item 3.  The proof needs only that j -> z xor S(T - x - y_j) is a bijection onto {0,1,2,3}.  Equality with j is a convenience.
7. Tree (8,2) carries 85 percent of all labelled remnants (159,073 of 187,958) and 92 percent of the full ones (7,087 of 7,737).  If a formalization is planned, a smaller tree for this row would shorten the certificate more than anything else.

## 5. What the tests showed beyond the text

1. At a full site with no other exit-only site, several options that are not regular have a second kind of reply, which consumes A instead of B.  It is not needed.
2. At an entrance-only site every reply to a move outside the remnant empties the site.  The value after the reply is then a plain XOR of forest values.  The statement "an entrance-only site with remnant D, standing alone, has value P xor k_h(D)" therefore needs induction only over smaller remnants of the same copy.  Sections 2.4 and 2.7 together verify that statement for every remnant with a finite label.

## 6. Limits of this review

1. **Conditional.**  The theorem rests on the Lichtenstein-Sipser corollary.  I checked its statement and convention as described in Section 2.11.  I did not check its proof.
2. **Computational, three implementations.**  The tree lemma.
3. **Computational, one implementation plus my reading.**  The induction step.  My test is a program, not a proof.  It is exhaustive for moves inside remnants, for full, exit-only, start, and clean entrance-only sites, and for entrance-only sites with a missing copy.  For moves outside the remnant at an entrance-only site, and for external edges into such a site, it uses the class argument of Section 2.4.  Section 2.8 repeats the step on whole positions with the true g, on a sample.  It assumes four properties of g from page 4:  g depends only on posts and external edges, g is at most 2, g does not change when the post of an entrance-only site disappears, and the restricted moves are exactly the options of g.
4. **Argument plus samples.**  Planarity in general (page 8, read and accepted, 208 graphs tested).
5. **Exact, no induction.**  The three facts and two consequences of Section 2.7.
6. No formal verification.  No human specialist has read the draft.
7. One false alarm, for the record.  An intermediate version of `universal.py` reported 164 failures.  They came from my script, not from the draft.  It identified the damaged copy by its vertex mask alone, and the mask of one remnant of tree (8,2) equals the full mask of the 29-vertex private trees.  The script now identifies the copy by kind, index, and mask.

## 7. Files in this package

`Planar_Arc_Kayles_Note_from_Claude_1.md` (this note) and the folder `claude_checks/`:  `README.txt`, `pakcore.cpp`, `sim.py`, `universal.py`, `stated_replies.py`, `global_walk.py`, `run_all.py`, `mutation_tests.py`, `structure.py`, `trees_from_page9.txt`, and `logs/` (`run_all.log`, `stated_replies.log`, `global_walk_start4.log`, `global_walk_start8.log`, `mutation_tests.log`, `structure.log`, `astra_programs_rerun.log`).  `python3 run_all.py arms.txt` reproduces Sections 2.1, 2.2, 2.4, 2.6, and 2.7 in about 6 minutes.  `README.txt` lists the commands for the other sections.
