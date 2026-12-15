# Explicit finite dynamical system division: decision and counting

Registered as [PALOMAR-2026-12-06-000040 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000040&version=1) at source commit
[`f9f3d4a`](https://github.com/nuuttikuosa/finite-dynamics-division-lean/tree/f9f3d4aef711324368ed9d3b5adf33873d458439/theorem-one-corollary-three).
The record lists NanoDa and con-ron verification. See the repository's
[scope and evidence summary](../REGISTRY_STATUS.md) for the exact coverage.


This project formalizes Theorem 1 and Corollary 3 of Nuutti Kuosa,
*Division of Explicit Finite Dynamical Systems Is NP-Complete*
([hexagon:2611.00886v2](https://hexagonmath.org/2611.00886v2)). The statements
were compared with the revised manuscript dated 5 December 2026, whose
`main.tex` has SHA-256
`41c97fc170ab8361f5cd77ee6275a9d5f9cd1241e363229d24142e81ede00b5a`.
This hash identifies the comparison manuscript. The published v2 source
has a different file hash and preserves the statements of Theorem 1 and
Corollary 3. See [CITATION.cff](../CITATION.cff) for the paper citation.

The definitions in the challenge spell out the machine model and the
encoding; the solution proves the same statements via the machine-checked
development. Its 3-SAT construction uses the general interval lemma from
the revised manuscript: a prime-label grid is embedded in the coprime-axis
grid, and its array-to-quotient bijection is obtained from the general
lemma. This identifies the main dependency in the paper's proof. It is not
a claim that Lean follows every sentence of the paper line by line.

## Compared statements

* `theorem_one`: division of arbitrary nonempty explicitly given successor
  tables is NP-complete. The language permits non-bijective successor maps.
* `corollary_three`: counting quotient isomorphism classes for explicit
  permutation inputs is #P-complete under parsimonious polynomial-time
  reductions. The count is of classes, not labelled presentations.
* `restricted_reduction`: every #P function has a parsimonious reduction
  to instances satisfying, simultaneously, the following properties:
  divisor cycle lengths occur with multiplicity one, are squarefree and
  pairwise coprime; target cycle lengths are squarefree; and there is a
  quotient of the disjoint sum `B+B` by `A`. This includes negative
  division instances. `ProductQuotientClasses` defines quotient classes
  by isomorphism of actual synchronous products.

Machine time is polynomial in the given explicit bit encoding, not just
in the length of the produced output. The unrestricted bit-string parser
is not part of this claim: complexity classes use typed valid instances
with the explicit encoding specified in the challenge.

## Reproduction

Linux, Lean 4.35.0, the committed Lake manifest and a working `bubblewrap`
are required. The `NPComplete/` sources originate from v0.6.0, commit
`6007371ec94df3732d9e80d5333d1dc29a720ede`. The `ExplicitDivision/`
sources are the dependency closure of the verified development, ported
to the Lean module system. Formerly private helpers receive a module-specific
name to avoid collisions after exposure. The proof-side library is not a
trusted statement dependency: `Challenge.lean` imports only Mathlib.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
bash scripts/verify-comparator.sh
```

The `sorry` placeholders in `Challenge.lean` state the three claims and
are replaced by `Solution.lean` through Comparator; they are not axioms
of the checked solutions. The axiom audit allows only `propext`,
`Classical.choice`, and `Quot.sound`. The optimized state bound in Section
4.3, the prime-square binary extension, and other corollaries are not
included among these three compared claims.

For an additional local con-ron replay, run
`bash scripts/verify-comparator.sh --con-ron`. An earlier Tesla test on
6 December 2026 exhausted con-ron's internal reduction fuel on the upstream
theorem `NPComplete.CookLevin.uniformEmitDispatchPoly_eval`; that local run
did not establish con-ron acceptance. The subsequent
[registered verification](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-06-000040&version=1)
at commit `f9f3d4a` records both NanoDa and con-ron.
This updates the status of the registered result without reclassifying the
older local run. The registry records the exact tools and evidence; a new
local replay remains a separate execution.
