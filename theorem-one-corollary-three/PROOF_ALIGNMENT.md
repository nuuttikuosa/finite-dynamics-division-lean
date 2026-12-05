# Alignment with the 5 December 2026 manuscript

This document is a reading guide, not an additional kernel-checked theorem.
The reference source is `main.tex` with SHA-256
`41c97fc170ab8361f5cd77ee6275a9d5f9cd1241e363229d24142e81ede00b5a`.
Its Theorem 1 appears near source line 86, the general interval lemma near
line 318, the Boolean reduction near line 495, and the counting corollary
near line 805. The committed Lean files, not these line numbers or this
document, determine the compared statements.

* The arbitrary coprime-axis construction and its quotient bijection are
  in `ExplicitDivision/GeneralLemmaTwo.lean` and its `Coprime*` imports.
  In `ExplicitDivision/LemmaTwo.lean`, `PrimeGrid.asCoprime` constructs
  the prime-label specialization used by the Boolean reduction, and
  `Intervals.asCoprime` transports its interval data. The definition
  `PrimeGrid.Intervals.arrayQuotientClassEquiv` uses the general
  `CoprimeGrid.Intervals.arrayQuotientClassEquiv` directly. The checked
  `PalomarDivisionCompleteness.normalizedArrayQuotientEquiv_from_general`
  identifies the resulting bijection used in the SAT construction.
* The duplicated-coordinate geometry, copying and local interval tests
  live in the `Section3*` modules. `Section3Reduction` composes their
  assignment-to-array bijection with the general-lemma specialization;
  empty cases and unused variables are treated separately.
* The compiler and its bit-time proof, the explicit table semantics and
  NP verifier are linked by `TheoremOneComplete`. The theorem applies to
  arbitrary successor tables, not only permutations. Complexity is stated
  in the typed-input machine model defined explicitly in the challenge.
* `Section33Restrictions` proves the stated cycle restrictions.
  `CountingDouble` treats the rational half assignment and the fixed empty
  cases and obtains a quotient for the doubled target. The compared
  `restricted_reduction` puts both properties on each output of a single
  parsimonious reduction.
* The counting verifier uses canonical fixed-width cycle-multiplicity
  certificates. The parsimonious source construction and polynomial-time
  compiler culminate in `CountingCorollaryThreeComplete`.

The Lean development verifies the indicated mathematical and machine-time
claims, not the typography or every sentence of the manuscript's proof.
The optimized Section 4.3 state bound and the later prime-square results
are separate from this project. The typed-input statement does not itself
assert a separate rejection theorem for arbitrary malformed bit strings.
