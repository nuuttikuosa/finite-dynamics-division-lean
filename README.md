# Quotient classes in the prime-square interval construction

The [general interval realization lemma (Lemma 2)](lemma-two/) and
[explicit division complexity (Theorem 1 and Corollary 3)](theorem-one-corollary-three/)
are separate Lean projects in this repository. All three projects use the
repository's Apache-2.0 licence.

## Registered entries and later local development

| Paper scope | Palomar entry | Pinned source commit |
| --- | --- | --- |
| Lemma 2: general interval realization | [PALOMAR-2026-12-05-000097 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000097&version=1) | [`70a2a57`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/70a2a578eaf37822a412b3bd18952ed37bf4f6e8/lemma-two) |
| Lemma 6: prime-square quotient bijection | [PALOMAR-2026-12-06-000001 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000001&version=1) | [`fd36600`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/fd36600292ab9e2b6ee67f750f3e7ada1d984ece) |
| Theorem 1 and Corollary 3: explicit decision/counting completeness | [PALOMAR-2026-12-06-000040 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000040&version=1) | [`f9f3d4a`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/f9f3d4aef711324368ed9d3b5adf33873d458439/theorem-one-corollary-three) |

The three registered records list NanoDa and con-ron verification for their
pinned commits. See [registered scope and evidence](REGISTRY_STATUS.md) for
the exact claims and the distinction from human peer review.

The [6 December local binary snapshot](provenance/prime-square-binary-lean-20261206.zip)
also preserves the later certificate/verifier and NP/#P-membership development.
It is additional source material, not part of the three registered claims.

## Root project's mathematical statement

This Lean project records Lemma 6 of the revised manuscript *Division of
Explicit Finite Dynamical Systems Is NP-Complete* by Nuutti Kuosa
(manuscript revision of 5 December 2026). The published paper is
[hexagon:2611.00886v2](https://hexagonmath.org/2611.00886v2).
See [CITATION.cff](CITATION.cff) for the paper citation.

Given distinct odd primes \(p_1,\ldots,p_D\), with \(D\ge1\), put
\(A=C_4+\sum_j C_{p_j^2}\). A site chooses \(p_j\) or \(p_j^2\) in each
coordinate. A face fixes a subset of those coordinates and leaves the rest
free. For a face \(e\), the interval \([L_e,R_e]\) constrains the sum
\(f_e(x)\) of the entries at the adjoining sites, with each entry weighted by
the product of its labels in the free coordinates. At a full site the interval
is \([0,\kappa_v]\). The interval endpoints are integers between zero and
the corresponding weighted sum of the site capacities. Write \(d_e\) for
the product of the fixed labels and \(U_e=R_e-L_e\). With an even number of
free coordinates put \(z_e=f_e-L_e\), and with an odd number put \(z_e=R_e-f_e\).
Then the construction uses

\[
Y(x)=\sum_e\bigl(z_e(x)C_{4d_e}+4(U_e-z_e(x))C_{d_e}\bigr),\qquad
B=A Y(0).
\]

If some site has positive capacity and the intervals admit a rational feasible
array, then \(B\) is the cycle sum of a nonempty permutation. The map
\(x\mapsto Y(x)\) gives a bijection from feasible integral arrays to the
isomorphism classes of all finite quotients of \(B\) by \(A\). The inverse
reads the coefficient at the marked full-site length. For any state map
whose synchronous product with \(A\) is isomorphic to \(B\), the map is
conjugate to the realization of exactly one feasible integral array.

## Checked declarations

- `PalomarLemmaSix.quotient_bijection`
- `PalomarLemmaSix.all_quotient_maps`

`Challenge.lean` states the construction using only Lean and Mathlib. Its
two `sorry` placeholders are the declarations targeted by Comparator.
`Solution.lean` proves both declarations using the ported proof modules. The
new `ProductQuotientClasses` definition uses the actual product isomorphism.
In `Solution.lean`, `productQuotient_iff` identifies it with the original
formalization's equation on permutation classes. `Axioms.lean` imports only
the solution.

## Earlier Lean development

The [source snapshot of the earlier prime-square formalization](https://github.com/nuuttikuosa/finite-dynamics-division-lean/blob/0b3bf1401bac44d60e0255ea9b2355921f8b66cb/provenance/prime-squares-lean-audit-20261205.zip)
contains the Lean project as supplied for the 5 December 2026 audit, before
the Palomar module port. `SOURCE-SHA256SUMS` inside the archive records its
files. The present proof reuses its square-interval construction, recovery
of quotient cycle coefficients, and passage to permutation classes, including
the arbitrary-map coverage in `SquareScopeAudit.lean`.

For the Palomar statement, `Challenge.lean` restates the definitions using
Lean and Mathlib imports. The added `ProductQuotientClasses` interface
expresses quotient membership through an isomorphism of actual synchronous
products. In `Solution.lean`, `productQuotient_iff` connects this predicate
to the earlier class equation and `quotientView` transports the bijection.
The `verification/tested-sources.sha256` file records the earlier Tesla run
and its original metadata. The Lean proof and Comparator configuration remain
the files checked in that run.

## Reproduce the checks

Use Linux with `elan` and `bubblewrap` and a host that permits the namespaces
needed by `bubblewrap`. Lean 4.35.0 and the Mathlib revision are pinned in the
project files. From the project root run

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
bash scripts/verify-comparator.sh
```

The script registers the toolchain's bundled NanoDa kernel alongside Lean.
The `--con-ron` option also runs the bundled con-ron checker.

The port reuses the audited square-interval proof. It separates the generic
quotient facts from the reduction modules, so the package needs no SAT or
complexity development. The dependency manifest retains the original Mathlib
pin. The package is licensed under Apache-2.0.
