# A Lean proof of Planar Bipartite Arc Kayles

Mark Steere (with AI assistance) · 26 December 2026

This directory contains a Lean 4 formalization of the main theorem of [*Planar Bipartite Arc Kayles*, version 2.1.1](../v2.1.1/Planar_Bipartite_Arc_Kayles.pdf).

**Deciding the winner of impartial, normal-play Arc Kayles is PSPACE-complete on connected simple planar bipartite graphs of girth at least 10, maximum degree at most 34 and degeneracy at most 2.** The result holds when all three bounds are attained simultaneously.

The theorem uses the promise convention. The input is guaranteed to be a graph of the specified class. The proof gives a polynomial-space algorithm for general Arc Kayles and polynomial-time reductions that always produce eligible graphs, on both yes- and no-instances. It makes no assertion about recognizing these graph classes on arbitrary input words.

## Main results

| Theorem | What it establishes |
| --- | --- |
| [PAK.Completeness.promise](PAK/Completeness.lean) | The full promise theorem for both classes. |
| [PAK.Print.one_function](PAK/OneFunction.lean) | One polynomial-time program produces a graph with all the exact bounds and preserves both the Grundy value and the winner for every valid Geography input. |
| [PAK.Reduction.exact_board](PAK/Exact.lean) | The paper’s graph construction, including its sharper size estimate. |

The program uses a local subdivision rule. The paper’s preparation can subdivide fewer arcs. The two constructions have the same game and graph guarantees. The sharper size estimate applies to the paper’s construction.

The [graph restrictions](PAK/Classes.lean) and [complexity statements](PAK/Words.lean) specify the result precisely. The stronger proposition `PAK.Target.mainStatement`, which also requires rejecting graphs outside the promised classes, is not claimed here.

## Build and verify

Run the following commands from this directory with elan, Lean 4.33.0 and Python 3.10 or later. [lakefile.toml](lakefile.toml) pins the mathlib revision. All project-specific Lean dependencies are included.

~~~sh
lake update
lake exe cache get
lake build
lake env python3 -I -B verify.py
~~~

For a shorter check that omits the additional kernel replay, append `--quick` to the last command. To inspect the statement and the axioms alone, run `lake env lean review/Audit7.lean` after building.

~~~lean
import PAK
#check PAK.Completeness.promise
#print PAK.Target.promiseStatement
#print axioms PAK.Completeness.promise
~~~

Lean reports only `propext`, `Classical.choice` and `Quot.sound`. The final theorem uses none of the 31 axiom declarations in the bundled concept modules. The [verification record](verification/README.md) describes the independent review, the separate kernel replay and the two comments added after review. See [ORIGINS.md](ORIGINS.md) for credits, upstream revisions and license scope.

## License

The Planar Arc Kayles code in this directory is licensed under [Apache 2.0](LICENSE). See [ORIGINS.md](ORIGINS.md) for third-party credits and the scope of the license.
