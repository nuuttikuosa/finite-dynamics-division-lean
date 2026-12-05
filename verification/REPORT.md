# Tesla verification record

The source snapshot listed in `tested-sources.sha256` was checked on the
Tesla Linux server with the pinned Lean and Mathlib versions in
`environment.log`. The dependency cache was copied into the isolated project
for Comparator. The source files and manifests are sufficient to rebuild
with Lake without that cache.

| Check | Result | Log |
| --- | --- | --- |
| `lake build` | Success, 1,578 jobs | `lean-build.log` |
| `lake env lean Axioms.lean` | Both statements printed, with only `propext`, `Classical.choice` and `Quot.sound` | `lean-axioms.log` |
| `bash scripts/verify-comparator.sh --con-ron` | Both declarations accepted by Lean, NanoDa and con-ron | `comparator.log` |

The two `sorry` placeholders in `Challenge.lean` specify the statements to
compare. The solution and the ported proof modules contain no `sorry`,
`admit`, `native_decide`, `unsafe` declarations or unproved axioms. The
original development's `backward.isDefEq.respectTransparency` setting is
retained for proof elaboration. It leaves kernel checking in effect.

These logs record the run on Tesla. The public Palomar registry runs its own
verification during submission.
