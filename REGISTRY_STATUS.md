# Registered formalization scope

Status checked against the three public Palomar records on 6 December 2026.
These records pin source commits; a later documentation or archive update does
not change those registered snapshots.

| Paper scope | Palomar entry | Pinned source commit |
| --- | --- | --- |
| Lemma 2: general interval realization | [PALOMAR-2026-12-05-000097 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000097&version=1) | [`70a2a57`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/70a2a578eaf37822a412b3bd18952ed37bf4f6e8/lemma-two) |
| Lemma 6: prime-square quotient bijection | [PALOMAR-2026-12-06-000001 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000001&version=1) | [`fd36600`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/fd36600292ab9e2b6ee67f750f3e7ada1d984ece) |
| Theorem 1 and Corollary 3: explicit decision/counting completeness | [PALOMAR-2026-12-06-000040 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000040&version=1) | [`f9f3d4a`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/f9f3d4aef711324368ed9d3b5adf33873d458439/theorem-one-corollary-three) |

All three records have status `registered` and list NanoDa and con-ron in their
mechanical-verification evidence. Lean 4.35.0 and the dependency revisions are
pinned in the records and project manifests. The permitted axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

The records' review outcome is `neutral` with no listed warnings, and identifies
an AI reviewer. Registration and kernel checking are not independent human
peer review or a claim that every statement in the manuscript is formalized.

## Exact limits

- The general interval entry proves the realization/bijection, arbitrary-map
  quotient coverage, and the target state-count identity and bound.
- The prime-square interval entry proves its quotient bijection and arbitrary-map
  coverage. It does not by itself prove a complexity classification.
- The completeness entry proves unrestricted explicit successor-table
  NP-completeness and parsimonious quotient-class counting completeness. Its
  registered parsimonious reduction satisfies the stated divisor/target
  restrictions and divisibility of the doubled target. Restricted NP-hardness
  follows from that reduction; it is not a separately registered statement.
  The registered claims exclude the optimized state bound and binary
  prime-square extension.

The [new local binary source snapshot](provenance/prime-square-binary-lean-20261206.zip)
records the additional prime-square certificate, verifier and membership
work. Its source and captured checks are separate from the three registered
entries. In particular, adding this archive does not extend the Palomar scope
or register the binary NP/#P-completeness declarations. A separate submission
or an explicitly expanded version would be needed for that additional scope.

The local binary complexity declarations use typed, well-formed restricted
inputs. Recognition of this family among arbitrary raw bit strings, including
the primality tests used in the manuscript, has not been formalized. The
accompanying archive has SHA-256
`a96da3a28e0f63692b347fbc452b0aaff9c7218aac2822a8eae269ad70594268`.

The older [5 December source archive](provenance/prime-squares-lean-audit-20261205.zip)
is preserved. It already contains the earlier binary reduction development;
the new archive supplies the later membership/verifier extension as well.

## Verification evidence

- Lemma 2: general interval realization: [registered record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000097&version=1), [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47571412327).
- Lemma 6: prime-square quotient bijection: [registered record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000001&version=1), [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47574294352).
- Theorem 1 and Corollary 3: explicit decision/counting completeness: [registered record](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000040&version=1), [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/47583451442).

The earlier local con-ron failure recorded in the completeness project's README
is historical. Its subsequent registered run records both kernels. These are
different executions, and the old failure should not be erased or described as
a successful local replay.
