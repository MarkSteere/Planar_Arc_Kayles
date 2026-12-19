Claude's programs for the review of "Planar Arc Kayles" (draft of 19 December 2026)
===================================================================================

All programs here were written by Claude for this review.  Nothing is copied from Astra's files.
Astra's files were not changed.

  pakcore.cpp          C++ core: Arc Kayles Grundy values of sub-forests of one tree (vertex masks,
                       memo on connected pieces), the label k_h / K_h of page 3, the list of all
                       remnants whose label is computed, and an exhaustive test of every move inside
                       a remnant with a finite label (pak_remnant_check).
  sim.py               Site simulator: posts A and B, all tree copies of page 4, every edge of the real
                       graph as a move (tree edges, spokes, external edges).  Detached pieces are
                       released with their Grundy value.  Regularity and the contribution c_v are
                       coded from their definitions on page 4 and in the Proposition.
  universal.py         The induction step, tested move by move without using the restricted value g.
                       It accepts any reply that works.
  stated_replies.py    Plays the replies that the draft itself names on pages 6 and 7, with the
                       draft's offset formulas, for every value of ell.
  global_walk.py       The Proposition tested on whole positions of six small instances, with the
                       true restricted value g, along random walks.
  run_all.py           Steps 1-6: trees from page 9, tree lemma, remnants, sites, external edges,
                       cross-checks of the tools, three exact facts about a site standing alone.
  mutation_tests.py    Damages the construction in six ways and reruns the site tests.
  structure.py         Own builder of the graph.  Simple, connected, degree, 2-degenerate, planar
                       (networkx), and edge-for-edge comparison with build.py.
  trees_from_page9.txt Written by run_all.py:  h q n x (number of exit marks) [marks] parents
  logs/                Output of the runs of 20 December 2026 (2-core Linux machine, Python 3.13.18,
                       g++ 13.3.0).

How to run (needs g++ with C++17 and Python 3.8 or later; structure.py also needs networkx)

    python3 run_all.py path/to/arms.txt                             about 6 minutes
    python3 stated_replies.py                                       about 4 minutes, after run_all.py
    python3 global_walk.py 40 4                                     about 6 minutes, after run_all.py
    python3 global_walk.py 40 8                                     about 6 minutes, after run_all.py
    python3 mutation_tests.py                                       about 6 minutes, after run_all.py
    python3 structure.py trees_from_page9.txt path/to/Astra/folder  under 1 minute

The times are for one core.  Some logs were written while two or three of these programs
shared the two cores, and their time stamps are longer.

run_all.py compiles pakcore.cpp into libpakcore.so in this folder.  mutation_tests.py writes
files mut_*.txt and libpakcore_mut_*.so into this folder.  They can be deleted afterwards.

If Python runs with PYTHONSAFEPATH=1 (as on my machine), scripts do not see their own folder.
My scripts add it themselves.  Astra's rotation.py then needs PYTHONPATH set to its folder.

Added on 20 December 2026, after the note (see ../Addendum_of_20_December_2026.md)
----------------------------------------------------------------------------------

  outside_check.cpp    Second implementation, in C++, of the moves outside the damaged copy at an
                       entrance-only site:  spokes and edges of intact copies, the replies, and the
                       smaller targets.  Written from the graph, not from sim.py.
  outside_all.py       Runs outside_check.cpp for every remnant with a finite label and for the 24
                       missing-copy states.  It replaces the class argument of the note.
  sabotage_outside.py  Changes the numbers of copies and reruns outside_check.cpp.
  recount_R.py         Builds the set of remnants examined literally from its definition on page 3
                       of version 1.0 and compares it with pakcore.cpp and with check.cpp's counts.
  global_walk.py       Now takes a third argument "all":  every edge of the core is examined, with
                       no sampling.  Without that argument it behaves as before.

    python3 outside_all.py                                          about 20 seconds
    python3 sabotage_outside.py                                     about 30 seconds, after outside_all.py
    python3 recount_R.py path/to/arms.txt path/to/checked.txt       about 1 minute
    python3 global_walk.py 12 4 all                                 about 22 minutes, after run_all.py
    python3 global_walk.py 12 8 all                                 about 34 minutes, after run_all.py

outside_all.py compiles outside_check.cpp into liboutside.so in this folder.

logs/global_walk_start4.log and logs/global_walk_start8.log were written by the version of
global_walk.py that went out with the note.  The present version prints one more line at the
top, which says which options are examined.  The figures are the same.
