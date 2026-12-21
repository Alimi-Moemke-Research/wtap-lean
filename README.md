# Binary rounding for the weighted tree augmentation Cut LP

Morteza Alimi, Jarosław Byrka and Tobias Mömke

**The ordinary Cut LP for weighted tree augmentation has integrality gap at most
185998001/100000000 = 1.85998001.** The proof works on arbitrary finite trees.
For every feasible real vector $x$, a single distribution over augmentations
has $\Pr[\ell\in F]\le 1.85998001\,x_\ell$ simultaneously for every link.
For every nonnegative objective this gives an augmentation of cost at most
1.85998001 times the value of $x$, including when that value is zero.

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Local comparison](Verification.log) · [Citation](CITATION.cff)

## Polynomial running time

For nonnegative rational costs, Lean proves a deterministic polynomial-time
1.85998001 approximation. Both [machine statements](Challenge.lean) fix
a single multitape Turing machine before the instance. The constants $c,d$
in the bound $c(N+1)^d$ on time and work space are uniform over all bit
strings of length $N$. The machine returns its heads and work tapes to the
clean configuration specified by CSLib.

* **weighted_tree_augmentation** takes only a labelled tree, indexed links
  and nonnegative rational costs. It reports failure exactly when no
  augmentation exists. In that case the Cut LP is infeasible as well.
  On success the output is a success bit and a mask of the original links.
  The chosen augmentation costs at most 1.85998001 times the cost of
  every feasible real Cut vector and of every augmentation.
* **binary_rounder** takes the tree and links with a feasible rational
  Cut vector, followed by the costs. It returns an augmentation mask with
  the same bound relative to that vector. The input tree may have any degree.

The proof covers exact LP optimization, reduction to a binary tree, the
two-chain allocation, conditional purchases, support compression and
selection of a cheapest supported outcome. The [machine proof guide](Run/README.md)
explains why the bit lengths stay polynomial. The theorems make no claim
of strong polynomiality.

The ten deliberate holes in the Challenge specify the targets for comparison.
The Solution and its dependencies contain no proof holes. The proofs use only
`propext`, `Classical.choice` and `Quot.sound`. Minor improvements to the factor are
possible with larger numerical tables. We omit the refinement of less than 0.0008
because its current verification requires a compiler-trusted calculation.

## Mathematical content

The question is how much one loses when rounding the ordinary Cut LP.
A guarantee obtained using extra inequalities need not apply to this relaxation.
Controlling all marginals with one distribution lets the objective be chosen
after rounding. No strengthening of the LP or bound on the degrees is needed.

An instance is a finite nonempty undirected tree and an indexed family of links. For each
tree edge, the nonnegative fractional vector must put mass at least one across the cut
formed by deleting it. A safe choice preserves connectivity after the deletion of any
tree edge or any chosen link. These definitions refer directly to cuts of the original tree.

* **compact_rounding** proves the simultaneous marginal bound at $1.85998001$.
* **compact_gap** proves the same cost factor for any feasible real vector and
  any nonnegative objective. Both statements use only the ordinary tree and
  Cut LP hypotheses. The certificate is proved internally.
* **binary_rounding** takes a real potential and scalar inequalities independent of the graph.
  Each possible pair of arm masses must admit two compatible allocation functions and
  superadditive bonuses. The theorem gives a probability distribution over safe link sets.
  Every marginal is at most the corresponding fractional value times $g+2\mu$.
* **analytic_rounding** instantiates the construction at $47/25$.
  [QuarticBound.lean](QuarticBound.lean) uses $g=0.7705$, $\mu=0.55475$,
  $P(q)=0.04255q$, and the potential
  $Y(r)=1-0.7699r+0.5982r^2-0.5284r^3+0.2123r^4$.
  [ConvexDrop.lean](ConvexDrop.lean) reduces the main step to two boundary
  families by fixing the envelope argument. A supporting line to the potential
  bounds all targets at once. [Quintic.lean](Quintic.lean) and
  [QuarticCore.lean](QuarticCore.lean) prove the finite polynomial tests.
  [QuarticData.lean](QuarticData.lean) verifies the interval data in Lean's kernel.
* **analytic_gap** applies linearity of expectation and selection to every nonnegative
  objective, including a zero objective. The bound holds relative to any feasible vector.
* **strict_barrier** proves $7/4 < g+2\mu$ for the scalar conditions. It places no
  lower bound on the actual integrality gap.

Binary expansion allows the two arms born at one vertex to be allocated jointly.
Conditional rounding controls the probability of missing each edge. The potential
bounds this probability throughout the schedule. The last repair and projection back
to the original links give a distribution independent of the objective.
The scalar obstruction uses a fork with capacities one and zero.

### How the compact proof works

[Result.lean](Taper/Result.lean) instantiates the general theorem with
$g=0.79553131$ and $\mu=0.53222435$. For a fixed potential $Y$, threshold $s$
and slope $v$, [Good](Taper/Mix.lean) asserts that whenever $Y(r)\le s$ and
$r\le u$, the drop $Y(r)-Y(u)$ is at most $(u-r)v+p$. Convexity of $Y$
lets us interpolate in the threshold. For fixed threshold we can interpolate
in the slope as well. A mixed coefficient handles simultaneous changes.

[Boundary.lean](Taper/Boundary.lean) fixes $t=Y(r)-\mu q$. For each interval
between consecutive activation knots, the two vertical boundaries and the
chord of $Y(q)-\mu q$ suffice. [Price.lean](Taper/Price.lean) verifies a
supporting line and a source position for each endpoint test. The kernel
checks 272,777 vertical and 13,318 slanted intervals, including singleton
activation domains. [Rate.lean](Taper/Rate.lean) treats the rate cap and
zero activation. [Final.lean](Taper/Final.lean) combines all 48 profiles.
The data in [Data.lean](Taper/Data.lean) and the hints in the Block files
are ordinary Lean numerals. No external program is required for their validity.

### Separate quadratic test

* **table_rounding** takes an arbitrary integer table as input. If the test
  `WTAP.BinaryEnvelope.Sharp.accept` returns true, the table determines a
  marginal bound of $(g+2\mu)/C$, with $g$ and $\mu$ its integer numerators.
* **table_gap** converts the same acceptance result to a cost guarantee
  for every feasible real vector and every nonnegative objective.

The Challenge defines the complete arithmetic test directly.
The checker uses consecutive potential rows for intervals of
activation mass. On each clipped cell it bounds a quadratic by checking its
Bernstein coefficients. A search over suffixes handles all target knots.
[Sharp/Sound.lean](Sharp/Sound.lean) connects this finite calculation to
the continuous scalar hypotheses. The comparison verifies the implication for
every table. The compact proof uses the separate convexity argument above.


## Provenance and review

The project formalizes our binary rounding argument for the ordinary Cut LP.
The earlier unpublished Cut LP manuscript supplied the elementary potential
argument. The two-chain allocation, compact certificate and scalar obstruction
are described in the accompanying research manuscript. This repository distributes
the formal proof independently of the manuscript.

The statement uses the original tree cuts directly. There is no assumption of
an LP optimum, a degree bound or an externally certified table in either compact
theorem. The two general table statements have an explicit acceptance hypothesis.
The computational complexity statements use rational input data.
The Challenge defines the encoding and the tree cuts independently. Its
machine predicate uses canonical CSLib, a qualified statement dependency
under Palomar's policy. The proof uses CSLib Frontier. The [Solution](Solution.lean)
proves that the two machine outputs agree with the specified bit encodings.

AI assistance included mathematical exploration, the search for numerical
certificates, Lean proof development, the module port, preparation of the
comparison statements and testing. The authors directed the research. The
review recorded in [formalization.yaml](formalization.yaml) is an automated
review. The local checks do not constitute an external review or registration.

## Verification

With Elan installed, start at the repository root and run

```bash
sha256sum --quiet -c SHA256SUMS
lake build Solution Challenge
```

Lean 4.37.0 and the dependency revisions are pinned. The Challenge intentionally
produces ten placeholder warnings. For a separate local replay with Python 3
and Bash, run `WTAP_NANODA=1 bash verify.sh`. This exports the ten declarations,
the permitted axioms and the kernel primitives, prints both SHA-256 digests,
compares the statements with Con-Ron and rechecks the solution with Lean4Lean
and NanoDa. Omit `WTAP_NANODA=1` to skip NanoDa.

On Linux with bubblewrap available, `WTAP_COMPARATOR=1` also runs Lake's
comparator on those exports. For Lake's own sandboxed build and comparison,
run `lake comparator --config comparator.json` in a fresh checkout before
creating a `.lake` directory. [Verification.log](Verification.log) records
the separate local Palomar checks, including how the Challenge was isolated.
The registry performs its own build and comparison.

## Acknowledgments

Jarosław Byrka was supported by [Polish National Science Centre grant 2020/39/B/ST6/01641](https://projekty.ncn.gov.pl/en/?projekt_id=499897).

We thank Fabrizio Grandoni and Nathan Klein for valuable discussions
that initiated our interest in the Cut LP for WTAP.

## Licence

The formalization is licensed under the [Apache License 2.0](LICENSE).
