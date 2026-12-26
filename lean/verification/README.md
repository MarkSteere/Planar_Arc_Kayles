# Verification of the Lean proof

The statement checked is `PAK.Completeness.promise : PAK.Target.promiseStatement`. All checks use Lean's own kernel.

## Review and source comparison

Claude Fable 5.2, an AI model made by Anthropic, reviewed the proof on 26 December 2026 as Checkpoint 7. Claude reported compiling all 582 modules from source, running the verification script, checking all 581 non-root modules with `leanchecker`, and proving that a separate formulation of the theorem agrees by definition. The root file contains only an import and a comment. Claude also reported comparing the 412 upstream modules with their pinned revisions. At that stage only two proof references differed.

The reviewed archive has SHA-256 digest `cdec0940d861a05b20303b2f3bf2a78e7ad7edf5a44e228b8aab254c13fd56af`. Of its 582 library files, 580 are byte-identical here. Each of the other two has one added comment identifying an earlier modification. The proof terms and statements are unchanged. The Lake configuration and toolchain pin are byte-identical to the reviewed copies. Documentation, source checks and checksums have been updated for this distribution. See the [exact changes from upstream](../provenance/gate-proof.patch).

## Checks

| Record | What was checked |
| --- | --- |
| [Theorem audit](audit.txt) | All 897 public theorems from the PAK modules depend only on the standard axioms. The final theorem uses no upstream axiom declaration. |
| [Original target](original-target.txt) | The conclusion type-checks against the original target in a separate namespace. |
| [Independent statement](statement.txt) | A direct formulation using the graph, game and machine definitions agrees with the target by definition. |
| [Source comparison](sources.txt) | Reversing the two edits and their notices in memory restores all 412 recorded upstream digests. |
| [Kernel replay](replay.txt) | Three results were reconstructed in a base environment with Lean and mathlib dependencies and no PAK or Lax modules. |
| [Individual checks](leanchecker.txt) | The two modified modules, Geography hardness, the single program theorem and the final theorem were checked separately. |

The [replay program](../review/Replay7.lean) reads compiled project modules as data. It selects dependencies of the promise theorem, the polynomial-time transformation and the paper’s graph theorem. It rejects any project axiom, unsafe declaration or partial declaration in that selection. It then asks the kernel to replay the selected declarations and compares the three resulting theorem types with the original ones. The selection for all three results is larger than that for the promise theorem alone.

The tree and drawing calculations are supplementary. [Data checks](data.txt), [tree calculations](reference-check.txt) and [site calculations](site-check.txt) record their results. The proof itself uses Lean checks. The scripts in this directory and the review directory are outside the imports of the theorem.
