# Polynomial bit complexity of binary rounding

[Optimize.lean](Optimize.lean) contains two closed theorems with factor
$185998001/100000000 = 1.85998001$. Each gives a single deterministic
multitape Turing machine. The machine and the constants $c,d$ are fixed
before the instance is quantified. On any tape of length $N$, time and
work space are both bounded by $c(N+1)^d$, including cleanup of the work
tapes. See [TidyPolyTime](../Uniform/Frontier/Tidy.lean).

* **WTAP.Compact.weighted_tree_augmentation** takes a labelled undirected
  tree, indexed links and nonnegative rational costs. It reports failure
  exactly when no augmentation exists. In this case the Cut LP is also
  infeasible. On success it returns a mask of the original links. The
  selected augmentation costs at most 1.85998001 times the value of
  **every feasible real Cut vector** and of every augmentation.
* **WTAP.Compact.binary_rounder** takes a feasible rational Cut vector
  as well as the tree, links and costs. Its bound is relative to that vector.
  Both statements allow unbounded vertex degrees and zero optimum.

The [weighted input](../Uniform/Frontier/OptimizeInput.lean) lists the
counts in unary, the endpoints of every tree edge and link, and the
numerator and denominator of each cost in binary fields. The full machine
needs no LP vector, numerical witness or solution oracle on its input.
The proof gives polynomial bit complexity. It does not give a practical
running-time estimate or a strongly polynomial bound.

## How the computation is verified

1. [OptimizeCore](OptimizeCore.lean) solves the Cut LP on the original
   instance exactly, handles infeasibility and passes the resulting
   rational vector to the rounder.
2. [ExpandTree](ExpandTree.lean) and [Expand](Expand.lean) replace each
   vertex by a chain with one slot per original tree edge. The expanded
   tree has $n(e+1)$ vertices. A zero-cost link with fractional value one
   covers each new chain edge. Projection discards the auxiliary links.
3. [Rows](Rows.lean) computes the activation and potential data using
   the [verified numerical table](../Taper/Final.lean).
   [Pay](Pay.lean) and [PayTrace](PayTrace.lean) compute and certify
   the repair schedule. The exact cost factor is
   $g+2\mu=(79553131+2\cdot 53222435)/10^8$.
4. [Miss](Miss.lean) and [Target](Target.lean) compute the uncovered mass
   and the required gains at each visit. [Gain](Gain.lean) uses the
   [two-chain argument](../Uniform/Frontier/BinaryOffers.lean) to prove
   that the joint allocation LP on the current support is feasible.
   [JointMatrix](JointMatrix.lean) gives its zero-one formulation.
   [Joint](Joint.lean) obtains a rational solution and bounds its denominator.
5. [Local](Local.lean) and [BatchSpec](BatchSpec.lean) implement the
   conditional purchases. [Union](Union.lean) and [Visit](Visit.lean)
   prove the resulting marginal and coverage bounds for the actual masks.
   [Controller](Controller.lean) combines the visits with repair and
   support compression. [BinaryCost](BinaryCost.lean) selects a cheapest
   supported outcome. The final projection returns the original link labels.

## Why the denominators stay small

Bounding the number of arithmetic operations per visit would still allow
the bit length of the probabilities to grow exponentially. The key step
is to keep the inherited common denominator only once.

Let $d$ clear the right-hand sides of the joint LP, including the parent
probabilities $p_i=a_i/d$. The joint solution has denominator $dH$, where
a determinant bound controls the bit length of $H$ using the dimensions
alone. For a positive parent, dividing by $p_i$ gives conditional offers
with denominator $a_iH$. The local decomposition uses denominator
$a_iHt_i$ with $1\le t_i\le 2^{r^2}$, where $r$ is one plus the numbers
of fresh labels and edges. Multiplication by $p_i$ cancels $a_i$. Hence
$dH\prod_i t_i$ clears every child probability. This is the additive
bit-length estimate in [BatchGrid](BatchGrid.lean). Compression preserves
link marginals and edge-miss probabilities while keeping the number of
parents polynomial. The accumulated bit length over all visits is
therefore polynomial in the original input length.

## Comparison

The [Challenge](../Challenge.lean) defines the encoding and complexity
bound using canonical CSLib. In the [Solution](../Solution.lean) the
theorems `TreeAugmentation.weighted_tree_augmentation` and
`TreeAugmentation.binary_rounder` derive the two independent statements
from [Optimize.lean](Optimize.lean). The proof identifies the original
link mask with a list in increasing label order and converts fundamental
cut feasibility to the path-incidence formulation used by the algorithm.

Run the [root verification procedure](../README.md#verification) to check
both machine theorems together with the other eight results.
