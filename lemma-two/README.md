# The general interval realization lemma for permutation division

Registered as [PALOMAR-2026-12-05-000097 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000097&version=1) at source commit
[`70a2a57`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/70a2a578eaf37822a412b3bd18952ed37bf4f6e8/lemma-two).
The record lists NanoDa and con-ron verification. See the repository's
[scope and evidence summary](../REGISTRY_STATUS.md) for the exact coverage.


This Lean project records Lemma 2 of the revised manuscript *Division of
Explicit Finite Dynamical Systems Is NP-Complete* by Nuutti Kuosa
(manuscript revision of 5 December 2026). The published paper is
[hexagon:2611.00886v2](https://hexagonmath.org/2611.00886v2).
See [CITATION.cff](../CITATION.cff) for the paper citation.

## The result

Choose $D\ge1$ pairwise coprime axis lengths $Q_j\ge2$ and a guard length
$\omega\ge2$ coprime to every axis. The labels $H_j$ on an axis form a
nonempty set of divisors of $Q_j$ greater than one. Labels on the same axis
may share factors or divide one another. A site $v$ chooses one label in
each axis. A face $e$ fixes any subset of the coordinates, with label 1
denoting an unspecified coordinate. Let $d_e$ and $d_v$ be the products
of their labels. The sum on a face is

$$
 f_e(x)=\sum_{v\succeq e}(d_v/d_e)x_v,
$$

where a site extends a face by agreeing at every specified label. Site
capacities $\kappa_v$ are natural numbers. Give each face an integral
interval $[L_e,R_e]\subseteq[0,f_e(\kappa)]$, with $[0,\kappa_v]$
at each full site. Put $U_e=R_e-L_e$. Define $z_e=f_e-L_e$ for an even
number of unspecified coordinates and $z_e=R_e-f_e$ for an odd number.
The cycle sums are

$$
A=C_\omega+\sum_j C_{Q_j},\qquad
Y(x)=\sum_e\bigl(z_e(x)C_{\omega d_e}+\omega(U_e-z_e(x))C_{d_e}\bigr),\qquad
B=AY(0).
$$

If some site has positive capacity and the intervals admit a rational feasible
array, the signed construction gives a nonempty target permutation. Every
rational array $x$ satisfies $AY(x)=B$. Feasible integral arrays correspond
bijectively to quotient isomorphism classes, with inverse given by the
multiplicity of $C_{\omega d_v}$. The number of target states satisfies

$$
|B|=|A|\omega\sum_e d_e U_e\le |A|\omega 2^D\sum_v d_v\kappa_v.
$$

Every state map whose product with $A$ is isomorphic to $B$ is conjugate
to the realization of exactly one feasible integral array. The Lean proof
has no assumption on the state map's period spectrum.

## Checked declarations

- `PalomarLemmaTwo.interval_realization` verifies all three parts of Lemma 2.
- `PalomarLemmaTwo.all_quotient_maps` states coverage for maps on arbitrary
  state types. The product isomorphism supplies finiteness and bijectivity.

`Challenge.lean` imports Lean and Mathlib and defines the construction and
statements. Its two `sorry` placeholders are the statements checked by
Comparator. `Solution.lean` proves them using the ported development in
`ExplicitDivision/`.

`ExplicitDivision/SquareFromGeneral.lean` constructs the specialization
$\omega=4$, $Q_j=p_j^2$, $H_j=\{p_j,p_j^2\}$ and checks that the
transported bijection agrees with the existing Lean version of Lemma 6.
The full build and the axiom audit cover these theorems. The Comparator
configuration selects the two general declarations listed above.

## Reproduce the checks

Use Linux with `elan` and `bubblewrap` and a host that permits the namespaces
required by `bubblewrap`. Lean and Mathlib are pinned by the project files.
From the project root run

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
bash scripts/verify-comparator.sh --con-ron
node tests/adversarial-check.mjs
```

The Node.js script compares the feasible arrays to quotient histograms from
a separate search over all possible cycle lengths of a quotient. Its scope
and actual output are in `verification/`. The project is Apache-2.0 licensed.
