# Adversarial audit of the general Lemma 2

The source is the 5 December 2026 `np_division_v2_claude_followup_20261205`
manuscript, section 2 and its prime-square specialization in section 7.
The SHA-256 of `main.tex` is
`41c97fc170ab8361f5cd77ee6275a9d5f9cd1241e363229d24142e81ede00b5a`.

## Assumptions

`CoprimeGrid` requires $Q_j>1$, pairwise coprimality of the axes,
nonempty finite label sets, labels greater than one dividing their own
axis, and a guard $\omega>1$ coprime to each axis. The theorem requires
$D>0$. There is no primality requirement on the guard, an axis or a
label. Finite sets enforce distinct labels, and `Extends` uses equality
of labels on specified coordinates. `faceWeight_eq` proves that this
gives precisely the weight $d_v/d_e$ on incidence. It does not interpret
divisibility of two labels as incidence.

Capacities and bounds are natural numbers. The `Intervals` record enforces
the order, capacity bound and the full-site interval. Feasibility is
quantified over rational arrays and the nonempty target uses positive
capacity at at least one site. Neither condition requires an integral
solution. The separate manuscript remark replacing rational feasibility
by direct nonnegativity of the signed target is outside Lemma 2 as stated.

## All quotient classes

The forward identity is quantified over every rational array, including
arrays that violate an interval. `signedTarget_exact` shows that taking
natural coefficients at the end of the signed construction loses no
coefficient. The feasibility witness is used for this nonnegativity and
the support and cardinality consequences that follow.

The inverse starts with an arbitrary quotient cycle histogram. In
`project_quotient`, the return counts isolate each cycle of the divisor
before any restriction on the quotient support is used. This matters
when axis or guard projections hit the same target period. Positivity
in the guard projection forces a quotient period $b$ to have
$\operatorname{lcm}(\omega,b)=\omega d_e$ for an actual face $e$.
The resulting $b=\gcd(\omega,b)d_e$ could still have a proper guard
factor. One axis projection, which exists because $D>0$, would produce
a target period with that same proper gcd, which is impossible.

After reading the integral entries, `recover_quotient` compares the
actual histogram to the signed realization of those entries before
assuming feasibility. The greatest period with a differing coefficient
must share a factor with the guard and each axis. The gcd identities force
that period to be a marked full site. Its coefficient already agrees by
construction. Thus the whole realization agrees, and its nonnegative
coefficients imply feasibility. The argument includes sites of capacity
zero.

`all_quotient_maps` begins with an arbitrary state type and successor map.
Injecting it into the target using one state of the divisor gives
finiteness. The product isomorphism forces the map to be bijective.
Relabelling by a finite ordinal then produces an element of the quotient
class space used by the bijection. The reverse correspondence uses
isomorphism of the actual product. In part (c), the count $2^D$
comes from independently keeping or freeing each of a site's labels.

## Prime-square specialization

`SquareFromGeneralGrid.lean` uses $Q_j=p_j^2$, $H_j=\{p_j,p_j^2\}$ and
$\omega=4$. The site and face equivalences take exponents to labels.
The checked identities preserve incidence, weights, parity and all cycle
periods. `SquareFromGeneral.lean` identifies the same divisor, target and
realizations and transports the general bijection to the square model.
The theorem `arrayQuotientEquivFromLemmaTwo_eq` proves equality to the
existing Lemma 6 bijection. The equality uses the old construction's
forward map to identify the two equivalences. The transported map itself
is constructed by the general lemma. `lemmaSix_from_general` proves the
previous statement of Lemma 6 with those identified maps.

## Executed independent checks

The search uses every possible period up to the exact quotient state
count and filters candidates only by the cycle product and nonnegative
target coefficients. It checks full cycle histograms, rather than only
counting solutions. Five valid instances matched, including a singleton
composite label equal to the axis length, nested and overlapping labels,
colliding axis projections, zero capacities, and a rationally feasible
instance with no integral solution. The actual output is in
`adversarial-check.log`.

The negative control has $D=0$, $A=C_4$, $B=4C_4$ and capacity 1
at the unique empty tuple. Its two arrays yield $4C_1$ and $C_4$.
The exhaustive search also finds $2C_2$ and $2C_1+C_2$. Thus omitting
the dimension assumption would break the conclusion for a composite
guard.

## Verification

Tesla's complete package build succeeded with 1,586 jobs. The
`#check` and `#print axioms` output includes the two general Palomar
declarations, the internal proof milestones and the two specialization
theorems. All listed declarations use only `propext`, `Classical.choice`
and `Quot.sound`.

The sandboxed local Comparator run compared both general declarations.
Lean, NanoDa and con-ron accepted the proof. The logs and source checksums
bind the result to the supplied files. This is the Tesla verification of
the package. Palomar runs its own preflight and review for a submission.
