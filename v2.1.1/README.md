# Planar Bipartite Arc Kayles

**Mark Steere (with AI assistance) · Version 2.1.1 · 20 December 2026**

The twelve-page paper gives a reduction from directed vertex Geography to impartial normal-play Arc Kayles. It proves PSPACE-completeness on connected simple planar bipartite graphs of girth at least ten, maximum degree at most 34 and degeneracy at most two. The proof on pages 9–10 also attains all three bounds simultaneously. The verification scope and references are on page 12.

This directory stands alone. Keep the files together in their own versioned directory so earlier audits can continue to run with their original inputs.

## Building graphs

Use Python 3.10 or later. The constructor needs only the standard library. Run commands here. For example, the following source has one arc from 0 to 1.

```sh
printf '2 1 0\n0 1\n' | python3 build.py > graph.txt
printf '2 1 0\n0 1\n' | python3 build.py --exact-degree > exact-graph.txt
```

Give `n m s` followed by the m ordered pairs `u v` representing arcs. Vertices are numbered from zero. Input is already normalized as on page 2. The start s is previsited and has indegree zero. The digraph is weakly connected, planar, bipartite and loopless. It has no repeated arcs, indegree and outdegree at most two and total degree at most three. Opposite arcs count separately. Planarity is an input promise. The constructor needs no embedding.

The program chooses one arc per external cycle and subdivides it twice. With `--exact-degree` it then adds the two forced moves on page 10 if needed. Any sink works. The implementation takes the sink with the smallest vertex number. The initial Grundy value of the normalized source is preserved in either mode. The default chooses the smaller of the two labelings. To force one, use `--start-label 4` or `--start-label 8`.

The first output line gives the numbers of vertices and edges. Each remaining line is an unordered pair. For N final sites the first N vertices are exit posts in site order. The next N−1 are entrance posts in site order with s skipped. All later vertices are fresh tree copies. The smaller labeling gives at most ⌊2003N/2⌋ − 550 vertices.

## Reproducing the checks

Use a writable copy with Bash, Python 3.10 or later with assertions enabled, a C++17 compiler named g++, and Poppler's pdftotext. The main suite uses Python's standard library. If sha256sum is available, verify the supplied files before running anything.

```sh
sha256sum -c SHA256SUMS
bash run_checks.sh > actual.txt
diff -u results.txt actual.txt
```

The script compiles a local executable named `check_rooted`. If pdftotext is unavailable, run the following version. It omits only the two lines that check the supplied PDF.

```sh
bash run_checks.sh --tex-only > actual-tex.txt
grep -v '^Rendered PDF' results.txt | diff -u - actual-tex.txt
```

| Files | Check |
| --- | --- |
| check_appendix.py | Reconstruct all 24 marked trees on page 11 from the TeX and optionally the PDF. Compare the PDF offsets and copy lists on pages 4–5. |
| check.py | Apply the recurrence to labelled vertex sets and close the remnant families. Check distances, marks and exit availability. |
| check_rooted.cpp, test_rooted.py | Repeat the finite certificate calculation with rooted isomorphism types. Test valid variants and damaged certificates. |
| check_replies.py | Distinguish physical copies at intact sites, check local replies, the ten-cycle witnesses and both page 12 examples. Some tested changes of restricted value are deliberately more general than a given post pattern allows. |
| check_all_a.py | Combine row statistics to check every allowed combination of exceptions at an entrance-only site. Count identical intact copies by representative. This includes states that may be unreachable. |
| build.py, rotation.py, verify_post_edges.py | Test the constructor, compute Euler characteristics for specified rotation systems, and compare post and tree adjacencies with the certificate. |
| check_exact.py | Compare initial Geography values and inspect the optional extension on 55,890 labelled sources. This also runs in the extended suite. |

The two tree checkers count remnants differently. The Python program distinguishes 9,728 vertex sets across the rows. The C++ program groups them into 6,957 rooted types summed over the rows. Both check all 24 trees. Neither count drops repetitions across different rows.

## Extended checks

Install NetworkX 3.x for the expanded graph tests. The recorded runs used NetworkX 3.7. Run the following command to compare six outputs to their included text files. A mismatch stops the run.

```sh
bash run_extended.sh
```

- `check_normalization.py` checks the forced first mark and all choices in the normalization on the stated small inputs, including parallel arcs.
- `check_subdivision.py` deliberately subdivides **every** arc. Its 120 value changes are expected. It supplies the counterexample on page 3 to an unrestricted value claim.
- `check_selective.py` tests all choices of one arc per external cycle in the listed families, plus eligible individual arcs. All initial values agree.
- `check_exact.py` checks all starts through five vertices and start zero at six. For each extension it also removes the return arc as a control.
- `test_outputs.py` and its `--exact-degree` mode each test 224 expanded graphs, including planarity, bipartiteness, connectivity, degeneracy and girth. Both use the same 112 inputs and both labelings.

Small-instance tests supplement the mathematical proof. The local programs do not solve all expanded Arc Kayles graphs. The finite tree certificate enters the proof directly. The paper describes which separate source result has been formalized.

## Rebuilding the paper

Run pdfLaTeX twice on `Planar_Bipartite_Arc_Kayles.tex` in a separate writable copy. A TeX installation with Latin Modern, AMS packages, geometry, booktabs, TikZ, fancyhdr, microtype, xcolor and hyperref suffices. The figures and tree lists are in the source. The checksums cover the distributed files. A locally compiled PDF may have different metadata.
