# Planar Arc Kayles

Mark Steere (with AI assistance)

This repository holds two papers on the complexity of the game Arc Kayles and a Lean 4 proof.  Version 2.1.1 strengthens the result of version 1.0.  Each paper comes with its checking programs.  The Lean proof formalizes the theorem of version 2.1.1.

## Version 2.1.1

*Planar Bipartite Arc Kayles*, 20 December 2026.

**Theorem.**  Deciding the winner of impartial, normal-play Arc Kayles is PSPACE-complete on connected simple planar bipartite graphs of girth at least ten, maximum degree at most 34 and degeneracy at most two.  The result also holds with all three bounds attained simultaneously.

All files of this version are in the folder [v2.1.1](v2.1.1).  The [README](v2.1.1/README.md) of that folder explains how to run the programs.  The paper is [Planar_Bipartite_Arc_Kayles.pdf](v2.1.1/Planar_Bipartite_Arc_Kayles.pdf).  The release is [v2.1.1](https://github.com/MarkSteere/Planar_Arc_Kayles/releases/tag/v2.1.1).

## Lean proof

A Lean 4 formalization of the theorem of version 2.1.1, added on 26 December 2026.

Lean checks the theorem in its promise form.  The input is guaranteed to be a graph of the class.  The proof makes no claim about recognizing the class on arbitrary inputs.  For the final theorem, Lean reports only the three standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

All files of the Lean proof are in the folder [lean](lean).  The [README](lean/README.md) of that folder gives the exact statement, the build commands, the verification record, and the license of the Lean code.  The release is [lean-v1.0](https://github.com/MarkSteere/Planar_Arc_Kayles/releases/tag/lean-v1.0).

## Version 1.0

*Planar Arc Kayles*, 20 December 2026.

**Theorem.**  Deciding the winner of impartial, normal-play Arc Kayles is PSPACE-complete even on connected simple planar graphs of maximum degree at most 50 that are 2-degenerate.

The files of this version are at the top level of the repository.  The paper is [Planar_Arc_Kayles.pdf](Planar_Arc_Kayles.pdf).  The release is [v1.0](https://github.com/MarkSteere/Planar_Arc_Kayles/releases/tag/v1.0).

The folder [claude_audit](claude_audit) holds an audit of version 1.0 by Claude, an AI model made by Anthropic.  The audit does not cover version 2.1.1.

The README of version 1.0 follows, unchanged.

---

# Planar Arc Kayles

Mark Steere (with AI assistance) · Version 1.0 · 20 December 2026

The preprint gives a value-preserving reduction from directed vertex Geography to impartial, normal-play Arc Kayles. The output is a connected simple planar graph of maximum degree at most 50 and degeneracy at most two. The hardness proof uses the Lichtenstein–Sipser corollary on page 396 of *GO Is Polynomial-Space Hard* (1980).

## Files

| File | Contents |
| --- | --- |
| [Planar_Arc_Kayles.pdf](Planar_Arc_Kayles.pdf) | The ten-page preprint. Page 9 specifies all trees and marks. |
| [Planar_Arc_Kayles.tex](Planar_Arc_Kayles.tex) | LaTeX source including the two figures. |
| [arms.txt](arms.txt) | The 24 marked trees, one per line. |
| [check.cpp](check.cpp) · [checked.txt](checked.txt) | Certificate checker using vertex subsets and its expected output. |
| [check_rooted.cpp](check_rooted.cpp) · [rooted.txt](rooted.txt) | Second checker using rooted tree isomorphism types and its expected output. |
| [check_appendix.py](check_appendix.py) | Reconstructs all 24 rows from the tables in the TeX source and compares them with arms.txt. |
| [build.py](build.py) · [build_checks.txt](build_checks.txt) | Graph constructor and expected output for eight test builds. |
| [rotation.py](rotation.py) · [rotations.txt](rotations.txt) | Embedding checks for those builds and their expected output. |

## Verification

In the repository directory, use Python 3.9 or later and a C++17 compiler supporting GCC bit operations. Python needs only the standard library. Run without Python's optimization flag. These commands use a POSIX shell.

~~~sh
g++ -std=c++17 -O3 check.cpp -o check
g++ -std=c++17 -O3 check_rooted.cpp -o check_rooted
./check < arms.txt
./check_rooted < arms.txt
python3 check_appendix.py
python3 build.py --self-test
PYTHONPATH="$PWD" python3 rotation.py
~~~

Both C++ programs should finish with “All 24 rooted trees passed.” The state counts differ because the second checker identifies isomorphic rooted components. Each row contains h, q, n and x, followed by four exit marks only when q is below 4, then the parents of vertices 1 through n−1. Vertex numbering starts at zero.

The finite certificate establishes the tree lemma. The structural tests cover the sample builds. The preprint gives the general induction and planarity argument. No formal verification of the Arc Kayles result is claimed.

## Example

~~~sh
printf '3 3 0\n0 1\n1 2\n2 1\n' | python3 build.py > graph.txt
~~~

The first input line gives the number of vertices, the number of arcs and the already visited start. The remaining lines give ordered pairs. The input must satisfy the normalized source conditions on page 2. Planarity is a promise. The constructor emits the output vertex and edge counts followed by undirected pairs. The default start label is 4. Use --start-label 8 for the other coloring.

To rebuild the PDF, run the following command twice with a TeX distribution that includes pdfLaTeX, TikZ, Latin Modern, AMS packages, booktabs, fancyhdr, microtype, xcolor, geometry and hyperref.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error Planar_Arc_Kayles.tex
~~~
