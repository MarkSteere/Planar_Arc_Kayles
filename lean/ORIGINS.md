# Sources, credits and license scope

Mark Steere (with AI assistance) · 26 December 2026

## License scope

The Planar Arc Kayles code in this directory, including `PAK.lean`, every module in `PAK/` and the accompanying build and verification code, is licensed under the [Apache License, Version 2.0](LICENSE). Reused code retains its original licenses and notices. This license applies only to code in `lean/`. It does not extend to the papers, their data or the separate audit elsewhere in this repository.

## Arc Kayles proof

This formalization concerns the promise formulation of the theorem on page 1 of [*Planar Bipartite Arc Kayles*](../v2.1.1/Planar_Bipartite_Arc_Kayles.pdf). The tree data in data/trees.txt are the [published data for version 2.1.1](../v2.1.1/trees.txt).

Mark Steere directed the project. GPT-6.3 Astra prepared the formalization with contributions and independent review from Claude Fable 5.2. Claude supplied the split-address argument in PAK/Address5.lean, the combined statement and proof in PAK/OneFunction.lean, and the formulation used in review/Statement7.lean.

PAK/Posts.lean and PAK/Subdivide.lean adapt parts of Restriction.lean and Winner.lean from Planar Node Kayles. PAK/Offsets.lean adapts calculations from Bits.lean. The program reuses the Node Kayles enumeration, coloring and output proofs. PAK/Completeness.lean adapts ExitHardness by making the source premise explicit and applies the resulting theorem to the proved Geography result. The Arc Kayles membership proof is included.

## Original upstream versions

The two MarkSteere projects credit Mark Steere, GPT-6.3 Astra and Claude Fable 5.2 in their manifests. For third-party excerpts in the Node Kayles drawing argument see review/PNK_THIRD_PARTY.md. The Arc Kayles membership proof is from Édouard Bonnet and gpt-6-astra's *Arc Kayles is PSPACE-complete*. Reused sources retain their author notices.

| Namespaces | Original project | Revision |
| --- | --- | --- |
| Lax366914 and proofs | [Planar Node Kayles](https://github.com/MarkSteere/Planar_Node_Kayles/tree/ba150734cb307af60eac4f91c9c24d171fd2ab15/planar-node-kayles) | ba150734cb307af60eac4f91c9c24d171fd2ab15 |
| Lax512824 and proofs | [Directed Geography](https://github.com/MarkSteere/Planar_Node_Kayles/tree/a6036a7f94ac2c347f91d44192df29d861e1f940/geography) | a6036a7f94ac2c347f91d44192df29d861e1f940 |
| Lax434930 and proofs | [Classical complexity](https://github.com/EdouardBonnet/classical-complexity/tree/0c0840319318215fd7b36a9a822b81ce55cf6941) | 0c0840319318215fd7b36a9a822b81ce55cf6941 |
| Lax783278 and proofs | [Arc Kayles](https://github.com/EdouardBonnet/arc-kayles/tree/69f52e4edbc03ab31c63f2252c11b8edafb0b338) | 69f52e4edbc03ab31c63f2252c11b8edafb0b338 |
| Lax429075 and proofs | [Cook–Levin](https://github.com/EdouardBonnet/cook-levin/tree/905f2da2698d5b38002676f74632aa716e731389) | 905f2da2698d5b38002676f74632aa716e731389 |
| Lax68 | [Planar graph classes](https://github.com/lax-archive/lax-submissions/tree/f179bc81671b353be657432784d7dee68486b0bd/planar-graph-classes-v4-33) | f179bc81671b353be657432784d7dee68486b0bd |
| Mathlib | [mathlib4](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d) | db584cd6d46c92f209a44c0f1c829460d327499d |

The 412 modules from the six Lax projects include both definitions and proofs. The upstream concept declarations are preserved. No axiom declared in those modules occurs in the final theorem's dependencies.

Two proof references were changed. Each of the modified files includes a change notice.

- Lax429075Proofs/Tseitin.lean uses the proved lemma `gate_correct` from the same file.
- Lax783278Proofs/QuantifiedCNF.lean uses `Lax429075Proofs.gate_correct` from its existing import.

Both changes replace `GateCorrect.correct`. The gate proof and the statements are unchanged. The original dependency annotations in the upstream comments are preserved. See [the patch](provenance/gate-proof.patch) and [original digests](provenance/upstream.sha256). The command `python3 -I -B review/check_sources.py` reverses the edits and notices in memory before checking the hashes. SHA256SUMS covers the files distributed here.

The additional replay check uses the Lean 4.33.0 kernel interface Environment.replay. It follows the module-reading approach of LeanChecker from the Lean distribution, copyright Kim Morrison, Sebastian Ullrich and contributors, Apache 2.0. All auxiliary audit and replay code remains outside the imports of PAK.lean.
