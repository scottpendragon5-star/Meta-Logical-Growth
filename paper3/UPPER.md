# Paper III, Theorem 6.5 — quadratic budget for weighted tree proofs

[QuadraticBudget](../lean/MetaGrowth/QuadraticBudget.lean) proves both
bounds with no hypotheses about the existence of PA proofs. For every
$n\ge32$, the least cost $k$ among all qualifying descriptions exists
and satisfies $n^2<128k$ and $k\le An^2$ for a fixed constant $A$.

```lean
theorem quadratic_budget :
    ∃ A : ℕ, ∀ n : ℕ, 32 ≤ n → ∃ k, IsLeast (costs n) k ∧
      n*n < 128*k ∧ k ≤ A*n*n
```

Names below are relative to `MetaGrowth.Hardy.PA`. The cost set is
`Upper.costs` in [QuadraticUpper](../lean/MetaGrowth/QuadraticUpper.lean).
The result concerns the specified weighted tree calculus. Transfer to a
particular bit encoding is a separate question. The [DAG theorem](#unrestricted-sharing)
uses the same PA proof templates with a different cost measure.

## What has been proved

For each natural number $n$, the formula $\delta_n(z)$ defined by
`History.delta` is bounded and has no free variable other than $z$.
The length of $\exists z\,\delta_n(z)$ is at most $C(n+1)$ for one
constant $C$. Lean proves the following two claims in the standard model.

- There exists a witness.
- Every witness is strictly greater than $F_{\varepsilon_0}(n)$.

Consequently, for $n\ge32$ every proof of this sentence in the Hilbert
system of [PAEmbed.lean](../lean/MetaGrowth/PAEmbed.lean) satisfies
$n^2 < 128\,\mathrm{len}(p)$. The lower bound uses the existing
`Quadratic.quadratic_lower`. **Standard-model truth alone supplies no
short derivation in PA.**

`Upper.verified_scripts` supplies all four scripts. `Upper.quadratic_family` yields an
ordered PA proof ending in that exact sentence at cost at most $An^2$
for every $n\ge1$. The theorem `Upper.minimum_of_scripts` takes the
minimum over all qualifying descriptions, including other formulas.
It obtains $n^2<128k$ and $k\le An^2$ for that minimum $k$ when $n\ge32$.

The weight `Build.wt` charges $v+1$ for a de Bruijn variable of index $v$.
`Upper.costOf` charges every formula tree on every proof line, one
separator per line, and a separate copy of the output matrix. The
calculus uses implicit justifications as in `PAEmbed.Proof`. The transfer
to a particular serialized file format is outside these statements.

## The verified certificate

The ordinal code 1 denotes the empty Cantor expression, and $2i$ denotes
$\omega_i$, with $\omega_0=1$. Ordinary nonempty expressions can use
odd cons codes $2((e+t)^2+e)+3$ for exponent $e$ and tail $t$.
Multiple codes for an expression are allowed. This convention replaces
the separately certified tower sequence of Appendix C with a linear-size
closed term. The output is a strict common bound on the value and its
history, replacing the pairing used in the paper.

The bounded checker verifies a finite table with three kinds of entries.
They certify the repetition of an exponent, a fundamental-sequence
step, and a Hardy evaluation. The root computes $H_{\omega^\alpha}(x)$.
The existing theorem `F_eq_H` identifies this with $F_\alpha(x)$.

| Module | Main result |
|---|---|
| [HistoryFormula](../lean/MetaGrowth/HistoryFormula.lean) | `check_bounded` and `check_sem` verify the arithmetic formula and its interpretation. |
| [HistorySound](../lean/MetaGrowth/HistorySound.lean) | `runs_sound` proves correctness by well-founded induction, including histories without time stamps. |
| [HistoryTable](../lean/MetaGrowth/HistoryTable.lean) | `encode` realizes a finite set by divisibility tests with no unwanted entries in the checked range. |
| [HistoryBuild](../lean/MetaGrowth/HistoryBuild.lean) | `build_eval` constructs the finite supporting records. |
| [HistoryComplete](../lean/MetaGrowth/HistoryComplete.lean) | `graph_iff` proves that an accepted history exists exactly for the correct value on every tower input. |

The standard-model proof of existence uses transfinite induction in the
metatheory. The internal argument establishes progressiveness of the
totality formula using only the induction schema of PA.

## Proof assembly

[HilbertBuild](../lean/MetaGrowth/HilbertBuild.lean) compiles finite scripts
to actual `Proof PAax` extensions, preserving old lines. [HilbertLinear](../lean/MetaGrowth/HilbertLinear.lean)
proves the fixed-formula substitution bounds and logical combinators.
[CompactJump](../lean/MetaGrowth/CompactJump.lean) implements each selector
as $\forall u\,\exists x\,((p\to x=u)\land B(x))$. Ten binders leave
the next argument and sign at indices 0 and 2. The previous iterate occurs
once, and `Compact.weight` gives an exact affine weight. The semantic
jump theorem is separate from derivability inside PA.

[UpperWitness](../lean/MetaGrowth/UpperWitness.lean) defines the bounded
matrix. [UpperPack](../lean/MetaGrowth/UpperPack.lean) proves the last
step as a Hilbert script, using universal instantiation, reflexivity,
A1–A3 and modus ponens. [UpperCosts](../lean/MetaGrowth/UpperCosts.lean)
bounds the endpoint formulas uniformly even for arbitrary two-slot
predicates. `Upper.excursion` performs ascent and descent together,
keeping the earlier progressiveness lines available to the descent.

## From four scripts to two PA proofs

[UpperTemplates](../lean/MetaGrowth/UpperTemplates.lean) specifies the four
fields of `Upper.Templates`. The theorem `Upper.four_scripts` in
[UpperCover](../lean/MetaGrowth/UpperCover.lean) constructs them from two
ordinary PA proofs. Neither proof has a growth bound as a hypothesis.

| Field | Checked derivation | Arithmetic input |
|---|---|---|
| `peak` | [UpperPeak](../lean/MetaGrowth/UpperPeak.lean) uses progressiveness at ordinal zero and one, then equality substitution at $0+0$. | None for the guarded system |
| `fall` | [UpperJumpOut](../lean/MetaGrowth/UpperJumpOut.lean) and [UpperFall](../lean/MetaGrowth/UpperFall.lean) instantiate a jump at base ordinal zero and transfer the result from code $2i$ to code $2(i+1)$. | None for the guarded system |
| `initial` | [UpperInitial](../lean/MetaGrowth/UpperInitial.lean) derives both polarities and transports unpolarized progressiveness. | Discharged by `Upper.base_progress_pa` |
| `rise` | [UpperRise](../lean/MetaGrowth/UpperRise.lean) and [UpperSegments](../lean/MetaGrowth/UpperSegments.lean) derive the compact step from an ordinary jump and prove the latter by induction on a stage number. | Discharged by `Routes.coverage_pa` for the route guards |

The local deduction rules in [HilbertDeduction](../lean/MetaGrowth/HilbertDeduction.lean)
discharge assumptions with A1 and A2. Generalization shifts the local context
and uses A5. [UpperSelectors](../lean/MetaGrowth/UpperSelectors.lean),
[HilbertEquiv](../lean/MetaGrowth/HilbertEquiv.lean) and
[UpperPrefix](../lean/MetaGrowth/UpperPrefix.lean) eliminate the five
dummy variables inside PA. [UpperMatrix](../lean/MetaGrowth/UpperMatrix.lean),
[UpperChoice](../lean/MetaGrowth/UpperChoice.lean) and
[UpperPolarity](../lean/MetaGrowth/UpperPolarity.lean) derive the two matrix
equivalences and the next polarity law. The lemma `Rise.polarity_script`
uses only the old polarity law as a reference.

There is also an alternative route through a single derivation in PA with
one additional predicate letter. [UpperSchema](../lean/MetaGrowth/UpperSchema.lean)
checks substitution and a uniform cost bound, including arbitrary terms
under binders. [UpperReduction](../lean/MetaGrowth/UpperReduction.lean)
compiles that derivation to a script. The coverage route supplies the
induction directly, so it needs no such derivation as an input.

### Guard conventions

The formula family for the current reduction is `Upper.system d t r`.
The raw guards $d,t,r$ determine the notation domain and two comparison
relations. The wrapper makes three properties available by definition.

- The domain includes code 1 and every even number.
- Code 1 has no predecessors. The predecessor test at code 0 is equality
  with code 1. Other lower comparisons use $t$.
- The upper comparison includes the case $b=1$, $a=2i$, and the tested
  notation below code $2(i+1)$. All other cases rely on $r$.

These conventions explain why `peak` and `fall` require no arithmetic
hypotheses. The new construction specializes the raw guards. It does
not assert that arbitrary guards satisfy coverage.

### Arithmetic coverage in PA

[UpperRoutes](../lean/MetaGrowth/UpperRoutes.lean) defines a table of
proposed predecessor edges. A record for $y$ below $n$ must supply a plan
for every decomposition of $n$ into head exponent $a$ and tail $b$.
A plan either identifies $y$ with a domain element $b$, or supplies a
finite route from the cut at $b$ to the point $y$.

A cut at $c$ stands for the whole set $L(-,c)$. The initial cuts must
be at $b$, with no initial points. A cut added at the next stage must
decompose into a smaller exponent $e$ and a preceding cut $c$.
A new point can mark the endpoint of a preceding cut in the domain,
again with a smaller exponent. Each exponent comparison is checked
against the same table with the two bottom cases handled separately.
The formula checking a table contains no recursive call to itself.

[UpperRouteSteps](../lean/MetaGrowth/UpperRouteSteps.lean) proves in PA
that a cited edge yields a predecessor comparison by reusing the table.
This establishes `Segments.start` and `Segments.advance`. The proof in
[UpperRouteCover](../lean/MetaGrowth/UpperRouteCover.lean) also treats
the extra tower disjunct and the exceptional code 0. Its conclusion is

```lean
Routes.coverage_pa (t : Routes.Tables) :
  PAProves (Segments.coverage (Routes.lang t) (Routes.stages t))
```

This implication holds independently of which entries the table
formulas recognize. Its proof does not assume that a table exists
for any particular fundamental step. These guards need only support
the PA derivations. No equivalence with the full ordinal order, or
with the full comparison against $b+\omega^a$, is claimed.

[UpperRecords](../lean/MetaGrowth/UpperRecords.lean) instantiates all
five table formulas as `Routes.records`. A cutoff bounds the indices
queried by each divisibility table. `exact_table` verifies in the
standard model that any finite set of relevant records can be encoded.
The formulas allow multiple codes for the same Cantor expression.
The output matrix stays unchanged.

### Base progressiveness in PA

Write $l$ for `Routes.lang Routes.records`. The formula $A(a)$ says
that every input has an output and a history below a common bound.
`Upper.base_progress_pa` proves the universal closure of
$D(a)\to((\forall z\,(L(z,a)\to A(z)))\to A(a))$.
[UpperBaseCases](../lean/MetaGrowth/UpperBaseCases.lean) combines
the following five fields of `Routes.Base.Closure l`. Every field
requires a nonempty `Proof PAax` whose final line is the specified
formula. `Upper.base_closure` supplies all five.

| Field | PA formula | Proof in the `Henkin` namespace |
|---|---|---|
| `classify` | `splitCases` | [classify_pa](../lean/MetaGrowth/PAClassify.lean) constructs the lower edges for the successor and limit cases. |
| `zero` | `leafRun` | [leaf_pa](../lean/MetaGrowth/PAZero.lean) builds the two evaluation rows for the empty notation. |
| `extendRun` | `addCopy` | [extend_pa](../lean/MetaGrowth/PAExtend.lean) appends another run to the run on $i$ copies. |
| `successorRun` | `finishCopies` | [finish_pa](../lean/MetaGrowth/PAFinish.lean) packages the run on $x+1$ copies into the successor computation. |
| `limitRun` | `liftStep` | [lift_pa](../lean/MetaGrowth/PAFinish.lean) combines a fundamental step and the run at its target. |

#### Why the model arguments give PA proofs

[PAHenkin](../lean/MetaGrowth/PAHenkin.lean) starts with a formula that
has no PA proof. It constructs a complete consistent theory containing
its negation, choosing a witness for each failed universal formula.
[PAModel](../lean/MetaGrowth/PAModel.lean) quotients terms by equality
in that theory. The truth lemma treats open formulas, substitution,
and the two bounded quantifier axioms. The resulting countable model
satisfies the original PA axiom list and refutes the formula.
Thus `Henkin.complete_countable` returns `PAProves` for a formula valid
in every countable PA model under every assignment.

[PAOrder](../lean/MetaGrowth/PAOrder.lean) obtains discrete ordered
semiring laws from the 17 basic axioms. [PADefinable](../lean/MetaGrowth/PADefinable.lean)
uses countability to name parameters and requires a first-order formula
for every induction predicate. The induction proofs apply to nonstandard
elements too. [UpperClassify](../lean/MetaGrowth/UpperClassify.lean)
provides a separate check on standard natural numbers.

#### History construction in the models

[PAEncode](../lean/MetaGrowth/PAEncode.lean) encodes any definable
predicate on a bounded interval of positive indices. A common multiple
$d$ makes the divisibility tests by $di+1$ independent on that interval.
Induction constructs the table and proves the exact membership test.
[PAHistory](../lean/MetaGrowth/PAHistory.lean) interprets the original
bounded checker in these models. [PACert](../lean/MetaGrowth/PACert.lean)
and [PAUnpack](../lean/MetaGrowth/PAUnpack.lean) prove that certificates
can be merged, extended, packed and recovered. Recovery restricts the
table to checked rows before changing its bound.

For `extendRun`, [PAAppend](../lean/MetaGrowth/PAAppend.lean) builds
a table that appends the final computation's notation to the old
notation codes. [PAImage](../lean/MetaGrowth/PAImage.lean) transports
the copy, step and evaluation rows. When an old evaluation terminates
at $y$, the appended run starts at $y$. The proof also updates the
copy count and keeps the original rows needed by nested steps.

For `classify`, [PAEntries](../lean/MetaGrowth/PAEntries.lean) and
[PAGuards](../lean/MetaGrowth/PAGuards.lean) implement the domain and
comparison tables. [PAPath](../lean/MetaGrowth/PAPath.lean) extends
predecessor certificates by a single cut or endpoint. Two definable
inductions in [PAClassify](../lean/MetaGrowth/PAClassify.lean) suffice.
One constructs the requested copies. The other recurses on strictly
smaller numerical head codes after treating the empty head separately.

The completeness argument proves existence of fixed Hilbert proofs
nonconstructively. Their costs enter the constant $A$. The result does
not compute $A$ or output a concrete proof listing for each $n$.

## Unrestricted sharing

[DagBudget](../lean/MetaGrowth/DagBudget.lean) proves a linear structural
budget with no proof hypotheses. For every $n\ge 1$ there is a least
graph cost $k$ among all bounded existential descriptions reaching
$F_{\varepsilon_0}(n)$, with $n<2k+4$ and $k\le An$. In particular,
`Dag.tree_separation` proves that for every pair of natural numbers
$c,d$, the minimum tree cost eventually exceeds $ck+d$. Both minima
allow the matrix and the proof to vary independently.

The graph proof reuses the compact jumps of the tree construction. It
gives a second route to the unrestricted case of the [addendum](dag.pdf),
whose Section 3 uses the ordinary Gentzen jump.

1. [DagCache](../lean/MetaGrowth/DagCache.lean) charges constructors
   until an exact term or formula is found in an existing table.
   Each repeated Hilbert template has a uniform bound on this residual
   cost under every fixed substitution. `Build.Linear` retains the tree
   bound as its first component.
2. [DagSteps](../lean/MetaGrowth/DagSteps.lean) and
   [DagSeed](../lean/MetaGrowth/DagSeed.lean) put all raw iterates and
   numerals through level $n+1$ in one table of linear size. The only
   free slots of the previous predicate are 0 and 2. Both lie under the
   ten new binders of the next step, so substitution preserves the
   entire previous predicate literally. No edge carries a substitution.
3. [DagCompile](../lean/MetaGrowth/DagCompile.lean) bounds the cost of
   adding all intermediate lines of each ascent, peak and descent step
   by a constant. Initialization and packing occur once and use their
   tree bounds. [DagStore](../lean/MetaGrowth/DagStore.lean) constructs
   a valid table covering every emitted line, with each operand later
   than its parent.
4. [DagPointers](../lean/MetaGrowth/DagPointers.lean) proves equivalence
   at exactly the same cost between the decoded table and a list of
   constructor records with numerical operand addresses and one root
   address per proof line. Each record costs one unit, including each
   repeated line. A variable vertex costs an additional
   $1+\lfloor\log_2(\max(1,v))\rfloor$ for index $v$.
   The output matrix is recovered from the last line.
5. `Dag.linear_upper` gives a proof of the same explicit sentence
   $\exists z\,\delta_n(z)$ with graph cost at most $An$. For $n\ge32$
   the very same proof has unfolded length greater than $n^2/128$.
   [Dag](../lean/MetaGrowth/Dag.lean) supplies the lower bound for
   arbitrary qualifying descriptions.

The existence proof inherits the nonconstructive fixed PA proofs of
the tree theorem. It does not extract an executable proof generator.
See [Bit budgets](#bit-budgets) for the separate cost of addresses.

## Bounded sharing

[DagBatch](../lean/MetaGrowth/DagBatch.lean) duplicates the original
table once per batch of at most $b$ lines. The proof line list is unchanged.
A vertex may occur many times within a single line. It is charged once
for that line, independently of how often a premise is cited.

[DagWiring](../lean/MetaGrowth/DagWiring.lean) proves `priced_iff` for
an arbitrary cap function. Each line marks its root, and a marked vertex
forces its actual children to be marked on that line. The graph and
decoded-table formulations have exactly the same possible costs.
A common child address is required across all lines using a parent,
including when distinct vertices have equal unfoldings.

[DagBounded](../lean/MetaGrowth/DagBounded.lean) proves `bounded_budget`.
For $n\ge32$ and $b\ge1$, writing $f=n+\lfloor n^2/b\rfloor$, the
least cost $k$ satisfies $f\le260k$ and $k\le Af$. One constant $A$
works for all $n,b$. This includes caps larger than the number of lines.

## Bit budgets

[DagBits](../lean/MetaGrowth/DagBits.lean) proves Corollary 3 of the
[addendum](dag.pdf#page=4) for tables with implicit Hilbert premises.
In `MetaGrowth.Hardy.PA.Dag.Bits`, let $f=n+\lfloor n^2/b\rfloor$.
The theorem `stream_budget` gives a minimum length $k$ with
$$
 fR \le 2860k,\qquad k\le A fR
$$
for every $n\ge32$ and $b\ge1$, using one $A$ for both formats.
Here $R=1$ for signed relative fields and
$R=\lfloor\log_2(n+1)\rfloor+1$ for absolute fields.
`unrestricted_budget` gives the corresponding estimates with $f=n$.
The actual absolute field width is computed from the record count $d$.

* [BitTable](../lean/MetaGrowth/BitTable.lean) separates proof order,
  physical order and the order of dependencies. A certificate assigns a
  raw term or formula to each syntax vertex and marks it for every proof
  line using it. Each mark propagates through the same actual edges.
  Sorting the targets of all operand and root fields suffices for the
  structural lower bound. Unused records cannot dilute the field count.
* [BitSchedule](../lean/MetaGrowth/BitSchedule.lean) fits each Hilbert
  script into a constant number of lines, using equality reflexivity for
  spare lines and truncating at the required conclusion. The ascent and
  return visits occupy adjacent physical layers at consecutive steps.
  [BitLayers](../lean/MetaGrowth/BitLayers.lean) stores fragments up to
  exact cache hits. Predicate tails and numerals run in opposite directions.
* [BitLayout](../lean/MetaGrowth/BitLayout.lean) allocates disjoint slots
  for all vertices and lines. Each group of $b$ consecutive lines uses
  its own syntax copy. Within a copy, field displacements are at most
  $4W$ for a fixed layer parameter $W$. Only successor fields can cross
  copies. [BitCost](../lean/MetaGrowth/BitCost.lean) sums the extra
  distances by telescoping $\lfloor(j+1)/b\rfloor-\lfloor j/b\rfloor$.
  Every spare slot pays for a zero record.
* [BitCodec](../lean/MetaGrowth/BitCodec.lean) encodes $d$, the first line
  and variable indices with a unary digit count followed by binary digits.
  Each tag takes four bits. Relative fields add a sign to the unsigned
  displacement. Absolute fields reserve zero for the terminator.
  `Codec.unique` proves unique parsing through the end of a table, even
  with an arbitrary suffix. [BitStream](../lean/MetaGrowth/BitStream.lean)
  proves that physical records exist and that their serialized length
  equals the cost formula. `lengths` identifies the two sets of budgets.

For example, store zero at slot 0, the equation $0=0$ at slot 1 with both
operands at slot 0, and a single proof line at slot 2. The two header fields
cost 10 bits and the three tags cost 12. The four references, including
the terminator, take another 16 bits in relative mode or 8 in fixed mode.
The resulting lengths are 38 and 30 bits.

The format is fixed before reading a stream. Marks and unfoldings belong
to the validity proof. The bit stream contains no such certificates.
Validity uses the existing PA proof relation. The development does not
provide an executable PA verifier.

## General sharing functions

[DagGeneral](../lean/MetaGrowth/DagGeneral.lean) proves Theorem 6 of the
[addendum](dag.pdf#page=7). The names below are in
`MetaGrowth.Hardy.PA.Dag.General`. A `Rule f` requires monotonicity of
$f:\mathbb N\to\mathbb N$ and $f(1)\ge1$. Each vertex may serve up to
$f(d)$ lines, where $d$ counts all vertices and line records. The price
also includes binary variable labels. The mathematical comparison
requires no computability hypothesis on $f$.

Define $D_f(n)=\min\{t\ge n:n^2\le t f(t)\}$ and
$H_f(L)=\min\{L,\lfloor\sqrt{L f(L)}\rfloor\}$. In Lean these are
`scale` and `height`. The theorem `inverse` gives the exact equivalence
$D_f(n)\le L\iff n\le H_f(L)$.

- `general_budget` proves that the minimum structural price $k$ exists
  and $D_f(n)\le256k$, $k\le A D_f(n)$ for every $n\ge1$. The constant
  $A$ is independent of the function and the index.
- `general_family` uses the bounded-sharing construction at index $32n$
  with $t=D_f(n)$ and $b=\lfloor n^2/t\rfloor$. The inequalities
  $bt\le n^2\le2bt$ control the cost. The finite-cap lower bound forces
  the resulting record count above $t$, so $b\le f(t)\le f(d)$ even
  when $f$ jumps at $t$. The constructed sentence is
  $\exists z\,\delta_{32n}(z)$. It qualifies because every witness
  exceeds the higher threshold. The proof adds no padding to meet the cap.
- [DagThreshold](../lean/MetaGrowth/DagThreshold.lean) defines the least
  positive strict bound on least witnesses. The theorem `general_growth`
  gives $G_f\approx_{\mathrm{Lin}}F_{\varepsilon_0}\circ H_f$.
- `compare_scale` proves an exact criterion. We have
  $G_f\le_{\mathrm{Lin}}G_g$ precisely when there are natural constants
  $c,e$ with $D_g(n)\le cD_f(n)+e$ for every $n$. The affine map acts on
  the required budget at the same target index.
- `switch_scale` treats a cap that jumps from $1$ to $d$ at $d=T$.
  Then $D_f(n)=\min\{n^2,\max\{n,T\}\}$.

## The growth spectrum

Fix $0\le\alpha\le1$. A table with $d$ vertices and line records
combined permits at most $\lfloor d^\alpha\rfloor$ lines per vertex.
The cost minimized still includes the binary variable labels.

[DagPowers](../lean/MetaGrowth/DagPowers.lean) represents a rate by
a family of rational upper bounds $p/q$ in $[0,1]$ including 1.
Reading $\alpha$ as their infimum, the formal integer tests are

| Comparison | Required for every upper bound |
|---|---|
| $b\le\lfloor d^\alpha\rfloor$ | $b^q\le d^p$ |
| $\lceil n^{2/(1+\alpha)}\rceil\le d$ | $(n^2)^q\le d^{q+p}$ |
| $n\le\lfloor d^{(1+\alpha)/2}\rfloor$ | $(n^2)^q\le d^{q+p}$ |

The real-infimum interpretation is external. For a rational rate the
tests reduce in Lean to the single inequality at its own numerator and
denominator. The general theorems assume no computability of an arbitrary
family of upper bounds.

[DagScale](../lean/MetaGrowth/DagScale.lean) proves `spectrum_budget`.
For $n\ge512$, set $T=\lceil n^{2/(1+\alpha)}\rceil$. The minimum
$k$ satisfies $T\le256k$ and $k\le AT$ uniformly in the rate. The
construction first caps sharing at the rate evaluated at
$D=\lfloor(T-1)/256\rfloor$. The bounded-use lower bound forces the
resulting graph to have more than $D$ records, so its own cap suffices.

[DagEnvelope](../lean/MetaGrowth/DagEnvelope.lean) also derives the power
budget from the general theorem. The lemma `power_scale` gives
$T\le D_{b_\alpha}(n)\le2T$ for $b_\alpha(d)=\lfloor d^\alpha\rfloor$.
Consequently `spectrum_budget_all` extends the estimate to every $n\ge1$.
The envelope specializes the definition in DagThreshold. The theorem
`crossing` proves the
threshold equivalence, and `growth_spectrum` proves both affine comparisons
with $F_{\varepsilon_0}(\lfloor L^{(1+\alpha)/2}\rfloor)$.

[DagSpectrum](../lean/MetaGrowth/DagSpectrum.lean) proves strict separation
when the first rate has a rational upper bound strictly below a rational
lower bound of the second. This includes every pair of distinct rational
rates in increasing order. The theorem `infinite_chain` takes
$\alpha_i=i/(i+1)$. The two endpoints recover within-line sharing and
unrestricted sharing. At the upper endpoint `full_costs` proves equality
of the entire set of qualifying costs with the original graph model.

## Size-dependent bit budgets

Theorems 7 and 8 in the [addendum](dag.pdf#page=8) use the namespace
`MetaGrowth.Hardy.PA.Dag.Bits.Adaptive`. The sharing budget $f(d)$
depends on the number of physical slots, including spare zero records.
The header, labels and tags contribute to the price. Premises are implicit.

[BitGeneral](../lean/MetaGrowth/BitGeneral.lean) keeps the original
codecs and defines a new set of admissible streams. Write $w(x)=1$ in
relative mode and $w(x)=1+\lfloor\log_2\max(1,x)\rfloor$ in fixed mode.
With $r=w(n+1)$ define
$$
 S(n)=\min\{t\ge nr : n^2r\le t f(t)\}.
$$
For all $n\ge1$, `general_bit_budget` proves that the minimum bit
length $k$ satisfies $S(n)\le2860k$ and $k\le A S(n)$ with a single
constant for all positive nondecreasing caps and both modes.
`relative_scale` recovers the structural scale exactly. The upper proof
can enlarge a table to meet its chosen cap. `grow_cost` accounts for
the extra slots, header and every affected absolute reference.

[BitEnvelope](../lean/MetaGrowth/BitEnvelope.lean) proves `growth`,
using the integer height
$$
 J(L)=\min\{\lfloor L/w(L)\rfloor,\lfloor\sqrt{L f(L)/w(L)}\rfloor\}.
$$
Thus $G\approx_{\mathrm{Lin}}F_{\varepsilon_0}\circ J$.
The two bounds `height_scale` and `scale_height` handle width jumps.
`compare_scale` compares arbitrary modes and rules. The first envelope
is affinely dominated by the second exactly when the second scale is
bounded by a constant times the first at every positive target.

[BitPower](../lean/MetaGrowth/BitPower.lean) converts power caps to
the test $d\ge nr$, $(n^2r)^q\le d^{q+p}$ for every rational upper
bound $p/q$ of the exponent. `power_price` bounds $S(n)$ between the
least passing integer and twice that integer. `spectrum_budget` and
`growth_spectrum` give the budget and envelope. The [same convention](#the-growth-spectrum)
for real infima applies. [BitSpectrum](../lean/MetaGrowth/BitSpectrum.lean)
proves `bit_growth_spectrum` for each rational gap $\alpha<\beta$.
With $A$ for absolute and $R$ for relative references the result is
$$
 G_{A,\alpha}\prec_{\mathrm{Lin}}G_{R,\alpha}
 \prec_{\mathrm{Lin}}G_{A,\beta}\prec_{\mathrm{Lin}}G_{R,\beta}.
$$

[DagBitSpectrum](../lean/MetaGrowth/DagBitSpectrum.lean) proves the
equivalent minimum over possible table sizes (`variational`). At
$\alpha=1/2$, `stream_counterexample` gives arbitrarily large $n$
with $C K_A(n)<K_R(n)w_A(n+1)$ for every prescribed $C$. Both
prices minimize actual stream lengths. The cap in the earlier fixed-$b$
theorem stays constant while the table size varies.

## Incomparable envelopes

Theorems 9 and 10 of the [addendum](dag.pdf#page=10) use the namespace
`MetaGrowth.Hardy.PA.Dag.Inclusion`. A `Code` is a function from natural
numbers to booleans. In the following statements it denotes a set $X$.

* [DagStaircase](../lean/MetaGrowth/DagStaircase.lean) starts with $T_0=2$
  and sets $T_{i+1}=T_i^4$. Every even stage is enabled. Stage $2i+1$
  is enabled exactly when $i\in X$. The cap `limit` is the greatest
  enabled threshold at most $d$, or 1 if none exists. At an enabled
  threshold $n$, `exact_jump` gives the exact inverse scale $n w_m(n+1)$.
  This equality concerns the scale, while the minimum budget is bounded
  on both sides by constant multiples. At a missed odd stage, even the
  other reference format cannot compensate for the loss of sharing
  (`missed_jump`).
* [DagInclusion](../lean/MetaGrowth/DagInclusion.lean) proves `comparison`.
  One envelope is affinely dominated by another exactly when the first
  set is included in the second except for finitely many elements and
  the format rank does not decrease. Fixed width has rank 0. Relative
  and structural cost have rank 1. This rank test is for these specific
  caps, which all jump together infinitely often.
* [DagOrder](../lean/MetaGrowth/DagOrder.lean) uses Mathlib's
  `Antisymmetrization` for both quotients. `modFinEmbedding` and
  `productEmbedding` are order embeddings into growth degrees.
  Repeating each bit on an infinite column converts ordinary inclusion
  to almost inclusion (`repeat_iff`). Applying this to principal lower
  sets proves `countable_universality` and `countableEmbedding`.
* [DagAntichain](../lean/MetaGrowth/DagAntichain.lean) gives executable
  caps `columnCap i`. The codes are the disjoint columns with first
  coordinate $i$ under `Nat.unpair`. The theorem `infinite_antichain`
  allows different formats for different indices. For columns 0 and 1,
  `pair_crossings` gives failures of either proposed affine comparison
  at arbitrarily large budgets. Repeating graphs of binary sequences
  yields `continuum_degrees`, an injective family of incomparable
  quotient elements. This family permits arbitrary membership oracles.

For example, after importing `MetaGrowth.DagAntichain` the following
checks show which cap is larger at two odd stages.

```lean
open MetaGrowth.Hardy.PA.Dag.Inclusion
#guard columnCap 0 16 = 16
#guard columnCap 1 16 = 2
#guard columnCap 0 (2^1024) = 2^256
#guard columnCap 1 (2^1024) = 2^1024
```

The executable functions compute the sharing bounds. The growth
envelopes themselves are defined nonconstructively.

## Smoothing sharing caps

[DagSmooth](../lean/MetaGrowth/DagSmooth.lean) proves Theorem 11 of the
[addendum](dag.pdf#page=12) in `MetaGrowth.Hardy.PA.Dag.Smoothing`.
For a nondecreasing cap $f$ with $f(1)\ge 1$, define

$$
g(0)=0,\qquad g(d+1)=\min\{f(d+1),g(d)+1\}.
$$

Theorems `rule`, `unit_increment` and `greatest` show that $g$ is the
largest cap below $f$ starting at zero with successive differences
in $\{0,1\}$. It satisfies $1\le g(d)\le d$ for $d\ge1$.
Applying the operation twice gives the same function (`idempotent`).

* For a target $n$, put $r=w_m(n+1)$, with $r=1$ for structural cost.
  If $nr\le d$, then $S_{m,f}(n)\le d$ implies $S_{m,g}(n)\le d+k$
  for every cap $f$ exactly when $n^2r\le(d+k)(k+2)$ (`sharp_transfer`).
  The worst case is the cap that first changes from 1 to the record
  count at $d$. The uniform test over all targets and formats is
  $d^2\le(d+k)(k+2)$ (`uniform_iff`).
* For integers $p\ge0$ and $q>0$, the bound
  $qS_{m,g}(n)\le(q+p)S_{m,f}(n)$ holds universally exactly when
  $q^2\le(q+p)p$ (`golden_iff`). This gives the sharp multiplier
  $(1+\sqrt5)/2$ via its rational cut. This constant applies to the
  inverse scales. The minimum proof costs involve additional constants.
* `degree_preserved` and `spectrum_eq` prove that every growth degree
  survives in each format. For the smoothed staircase caps, `comparison`
  recovers the full mixed-format order. Both antichains and the
  simultaneous realization of every countable partial order follow.

For example, after importing `MetaGrowth.DagSmooth`, the switch at 16
gives relative inverse scale 25 for target 16 after smoothing.

```lean
open MetaGrowth.Hardy.PA.Dag
open Smoothing
#guard 24 * smooth (General.switchAt 16) 24 < 16*16
#guard 25 * smooth (General.switchAt 16) 25 ≥ 16*16
#guard cap (Inclusion.column 0) 16 = 3
#guard cap (Inclusion.column 1) 16 = 2
```

## Effective orders and comparison

[Section 13](dag.pdf#page=13) uses Mathlib's `Computable` and `Computable₂`.
The new declarations live under `MetaGrowth.Hardy.PA.Dag.Effective`.

* [DagEffective](../lean/MetaGrowth/DagEffective.lean) proves `universality`
  and `orderEmbedding`. For a `Primcodable` type with a partial order and a
  computable Boolean order test, decode the first coordinate of a pair
  and test membership in a principal lower set. Invalid encodings give
  false. A bounded forward fold computes the original staircase maximum
  (`fold_eq`). Both its evaluation and smoothing are uniformly computable.
  The same caps work simultaneously for all three formats.
* [DagSigma](../lean/MetaGrowth/DagSigma.lean) defines `SigmaTwo` using
  an existential natural followed by a universal natural and a total
  computable Boolean test. `Complete` adds computable many-one hardness
  for every such predicate on the naturals. For two uniformly computable
  cap families and fixed formats, `comparison_sigma` proves the upper bound.
  The test guesses a scale multiplier and checks feasibility transfer
  for each pair of threshold and scale. No envelope evaluation is needed.
* [DagComplete](../lean/MetaGrowth/DagComplete.lean) uses indices of type
  `Nat.Partrec.Code`. At stage $t$, test bounded evaluation of the current
  input. Emit 1 and increment the input on success. Otherwise emit 0 and
  try the same input again. The resulting code has finite support exactly
  when some input diverges (`finite_changes`). Specializing a search for
  counterexamples to a computable matrix reduces every $\Sigma^0_2$
  predicate to this condition (`reduce_missing`). The smoothed staircase
  evaluator is total and computable jointly in the machine and record
  count (`family_comp`). Both `fixed_target` and `comparison_complete`
  prove completeness for every choice of a single format.
* [DagClassification](../lean/MetaGrowth/DagClassification.lean) proves
  `equality_sigma` and `equality_complete`. The same family witnesses
  completeness of equality of affine growth degrees. Equality can be
  tested by comparing the join to the meet. For hardness, the empty
  support is always almost included in the support under test.

The two-sided index problem uses pairs of machine codes. Every input
generates valid caps, including codes for partial programs. Arbitrary
programs proposed as direct evaluators would require separate conditions
on their domains. No claim about the complexity of validating such
programs is needed here.

## Algebra of growth degrees

[Section 14](dag.pdf#page=14) fixes a format $m$. In the namespace
`MetaGrowth.Hardy.PA.Dag.Algebra`, `Level m` is the subtype of degrees
realized by admissible caps. Representatives need not be computable.

* [DagLattice](../lean/MetaGrowth/DagLattice.lean) constructs a
  `DistribLattice` and a `BoundedOrder`. Theorems `project_join` and
  `project_meet` identify join and meet with pointwise cap maximum and
  minimum. The computable degrees are closed under both operations
  (`effective_closed`). The bottom is precisely bounded sharing.
  The top test is $\exists C\ge 1\,\forall n,\ n\le C f(C n r_n)$ with
  $r_n=w_m(n+1)$, including the width inside the argument of the cap.
  By `meet_bottom`, two non-bottom degrees have non-bottom meet.
  Theorem `complemented_iff` classifies all complemented elements.
* [DagBoolean](../lean/MetaGrowth/DagBoolean.lean) makes `ModFin` a
  `BooleanAlgebra`. The shared even stages ensure that between two
  shared thresholds there is at most one optional jump. This gives
  pointwise preservation of intersection as well as union. The resulting
  `latticeEmbedding` is an injective `LatticeHom` (`faithful`).
  Its own least and greatest elements are strictly internal (`interior`).
  Complements in the image are therefore relative to those two elements.
  The full lattice is not complemented (`not_complemented`).

## Predicate substitution

[Sections 15 and 17–19](dag.pdf#page=15) use a single unary predicate letter.
Each written proof line contributes its tree node count. Variable labels
have unit cost. The output is read from the last line. The replacement
body has no separate charge. The namespace is `MetaGrowth.Hardy.PA.PredicateRule`.

* [PredicateRule](../lean/MetaGrowth/PredicateRule.lean) defines ordered
  proofs with substitution from any earlier theorem. The body may contain
  the letter again. Argument slot zero is filled by the occurrence term.
  Auxiliary free slots are closed with zero. `replace_ok` proves composition
  under capture-free substitution. `conservative` proves equivalence with
  ordinary PA for arithmetic conclusions.
* [PredicateControl](../lean/MetaGrowth/PredicateControl.lean) and
  [PredicateEmbed](../lean/MetaGrowth/PredicateEmbed.lean) give a direct
  infinitary embedding. On each dependency path a nonvacuous substitution
  pays for the replacement from the written result (`body_paid`).
  The interpreted sizes can be exponential in the total cost, while the
  cut rank is at most twice the cost plus a constant.
* [PredicateBudget](../lean/MetaGrowth/PredicateBudget.lean) proves
  `small_witness` for two independent parameters. Reaching
  $F_{\omega_k}(n)$ at cost $c$ requires $k<2c+6$ or $n<c+5$.
  For the diagonal, `budget` gives $n<2c+5$ and $c\le An^2$.
  The optimal exponent for unrestricted iterated substitution is open.
* [PredicateLibrary](../lean/MetaGrowth/PredicateLibrary.lean) restricts
  bodies to a finite list of arithmetic formulas. Each line is compiled
  once per interpretation into a single PA proof (`compile_library`).
  With $W$ the sum of their closed-slot sizes plus three for the seed,
  `library_budget` gives $n^2<128Wc$ and $c\le An^2$ for $n\ge32$.
  This yields quadratic cost for a fixed list. It does not give a uniform
  quadratic lower bound for lists of unbounded total size.

The following bounds concern the minimum tree cost for $F_{\varepsilon_0}(n)$.

| Allowed replacement bodies | Lower bound | Upper bound |
| --- | --- | --- |
| Fixed finite arithmetic library | $\Omega(n^2)$ with a library-dependent constant | $O(n^2)$ |
| Arbitrary arithmetic formulas chosen by each proof | $\Omega(n^{4/3})$ uniformly | $O(n^2)$ |
| Arbitrary formulas, including occurrences of $P$ | $\Omega(n)$ | $O(n^2)$ |

### Proof-dependent arithmetic bodies

[Sections 18–19](dag.pdf#page=18) allow any arithmetic body without
the letter $P$. The library can depend on the proof. Its specification
costs nothing. The height argument gives a uniform lower bound even
when $W$ grows so quickly that the fixed-list bound becomes weak.

* [PredicateMarks](../lean/MetaGrowth/PredicateMarks.lean) tracks the
  depth of the deepest predicate occurrence and the height at the seed.
  The heights needed for the first four layers of every interpretation
  lie in a sumset. [DepthSums](../lean/MetaGrowth/DepthSums.lean) covers
  these sums and the basic heights by at most $73m^3$ values when the
  input list has weight at most $38m^4$ and $m\ge1$.
* [PredicateSupport](../lean/MetaGrowth/PredicateSupport.lean) constructs
  the interpretation family from the proof. The written cost $c$ pays
  for every nonvacuous replacement, giving family weight at most $c+3$.
  [PredicateTrim](../lean/MetaGrowth/PredicateTrim.lean) uses a common
  trimming and a direct infinitary embedding with cut rank at most $146m^3$.
* [PredicateUniform](../lean/MetaGrowth/PredicateUniform.lean) proves
  `uniform_lower` for every qualifying proof and `arithmetic_budget`
  for the minimum over all libraries. For $n\ge32$ the minimum satisfies
  $n^4<1176^4c^3$ and $c\le An^2$. The more general `support_lower`
  applies to any proof admitting a common interpretation family closed
  under the required lookups, using a budget that also covers one sixth
  of its weight.
* [PredicateLimits](../lean/MetaGrowth/PredicateLimits.lean) shows
  that sumsets of weight $O(m^4)$ can fill $m^3$ consecutive values.
  A separate seven-line proof uses $P(x)\gets\neg P(x)$ once and admits
  no common finite family (`Negation.no_closed`). The examples concern
  the proof method. Whether subquadratic cost is attainable remains open.

### Unrestricted substitution and dependency segments

[Theorems 20 and 22](dag.pdf#page=20) apply to proofs with arbitrary
replacement bodies. Fix a reason for each row. Going backwards, choose
either premise of modus ponens. A substitution with no occurrence of $P$
resets the interpretation. A segment is any part of a dependency path
between resets. Its increments are the maximum logical depths of $P$
in the replacement bodies, with the root at depth zero. A substitution
$P(x)\gets P(t(x))$ contributes zero regardless of term size.

Let $c$ be the written cost of reaching $F_{\varepsilon_0}(n)$ for
$n\ge32$. Along every segment allow at most $k$ separately counted
increments and a total of at most $s$ for the rest. With $e=2^{k+2}$
and $K=64(k+4)^2$, the bound is

$$ n^e < K^e c^{e-1}(s+1). $$

For $s=0$ this gives exponents $4/3,8/7,16/15,32/31$ at $k=0,1,2,3$.
The bounds need no fixed library. The exponents approach one, so this
estimate alone leaves the general linear versus quadratic gap open.

Suppose $c\le An$. Choose **any** $r$ rows to ignore when counting
increments. All rows still contribute to $c$. For fixed $A,r$ and
large $n$, a single segment retains both $\Omega(\log\log n)$ positive
increments and $\Omega(n)$ accumulated depth. Across the proof the
number $m$ of distinct rows with positive increments satisfies
$n<2048^4\,16^m A^3$. In particular $m=\Omega(\log n)$. These are
necessary conditions. The segment can depend on the excluded set.

| Lean modules | Main results |
| --- | --- |
| [DepthBands](../lean/MetaGrowth/DepthBands.lean) | `band_cover` bounds repeated sums of a weighted list with an interval of possible remainders. |
| [PredicateRoute](../lean/MetaGrowth/PredicateRoute.lean), [PredicatePath](../lean/MetaGrowth/PredicatePath.lean) | Backward budgets, interpretation families by line, and extraction under exponential size growth. |
| [PredicateTradeoff](../lean/MetaGrowth/PredicateTradeoff.lean) | `Route.path_lower` proves the inequality above. |
| [PredicateSegments](../lean/MetaGrowth/PredicateSegments.lean), [PredicateNecessity](../lean/MetaGrowth/PredicateNecessity.lean) | `has_plan` provides a choice of reasons for every proof. `Plan.bounded_lower` and `Plan.residual_required` give segment bounds. `Negation.local_route` handles the seven-line example with $k=0,s=1$. |
| [PredicateNesting](../lean/MetaGrowth/PredicateNesting.lean) | `Plan.double_log_nesting` gives more than $k$ positive increments once $n\ge2^{2^{2k+A+6}}$. |
| [PredicateReach](../lean/MetaGrowth/PredicateReach.lean), [PredicateTrace](../lean/MetaGrowth/PredicateTrace.lean) | Count heights using actual segment sums. Excluding $r$ rows introduces at most $2^r$ possible shifts. |
| [PredicateJoint](../lean/MetaGrowth/PredicateJoint.lean) | `Plan.joint` and `Plan.simultaneous` give the two bounds on one segment. `Plan.log_rows` counts distinct rows in the entire proof. |

## Restricted induction

[Section 16](dag.pdf#page=16) uses the namespace
`MetaGrowth.Hardy.PA.Fragment`. The fragment index $\ell$ limits induction
bodies. The target $F_{\omega_k}(n)$ has height $k$ and input $n$.
These three parameters are independent.

* [Fragments](../lean/MetaGrowth/Fragments.lean) counts quantifier blocks
  at both polarities, reversing polarity in antecedents and under negation.
  Bounded quantifiers preserve the counts. Level zero is exactly bounded
  induction. This specifies the syntactic convention without requiring a
  conversion to prenex normal form. For $32L+168<(r+1)^2$, `compress`
  turns a PA proof of tree size $L$ into one of size at most $4L$ with
  induction level $2r$. The resulting bounded matrix has the same
  satisfaction relation for all assignments and no new free variables.
* [TowerControl](../lean/MetaGrowth/TowerControl.lean) and
  [FragmentScale](../lean/MetaGrowth/FragmentScale.lean) separate ordinal
  height and numerical control. Theorem `tree_tradeoff` gives
  $(k-1)_+^2\le32c+168$ or $2^{n+1}\le8c+12$ for tree proofs with $n\ge2$.
* [FragmentBudget](../lean/MetaGrowth/FragmentBudget.lean) proves
  `strip_budget`. There are absolute constants $A,B$ so that for $j\ge32$,
  $j\le n\le2^{j+1}$ and $\ell\ge Bj$, the minimum tree node count
  for $F_{\omega_{j+1}}(n)$ lies in $(j^2/128,Aj^2]$ and the minimum
  structural DAG cost lies in $((j-4)/2,Aj]$. This does not identify
  $B$ with 1.
* [FragmentFixed](../lean/MetaGrowth/FragmentFixed.lean) proves
  `fixed_budget` and `fixed_unbounded`. Even for $\ell=k$ fixed,
  the tree minimum exists and tends to infinity. The upper bound uses
  a binary numeral for the target value itself and a 29-line proof
  using only logical axioms and modus ponens. It is logarithmic in
  the **value**, leaving the sharp dependence on the input open.
* [FragmentSubstitution](../lean/MetaGrowth/FragmentSubstitution.lean)
  proves conservativity at every induction level when replacement bodies
  are bounded, including iterated substitutions with the letter present.
  [FragmentLibrary](../lean/MetaGrowth/FragmentLibrary.lean) shows the
  syntactic obstruction for unrestricted replacement. It also proves
  `regulated_budget`, giving quadratic tree cost on the same parameter
  range for a fixed finite library of bounded arithmetic bodies.
  For arbitrary proof-dependent lists of bounded arithmetic bodies,
  `Fragment.variable_budget` in `PredicateUniform` gives
  $j^4<1176^4c^3$ and $c\le Aj^2$ on the same range.

## Reproduction

From `lean/` with the pinned toolchain and Mathlib dependencies available,
run the following commands.

```sh
lake build MetaGrowth.QuadraticBudget
lake env leanchecker --fresh MetaGrowth.QuadraticBudget
lake build MetaGrowth.DagGeneral
lake build MetaGrowth.DagClassification MetaGrowth.PredicateJoint
lake env leanchecker --fresh MetaGrowth.PredicateJoint
lake env leanchecker --fresh MetaGrowth.DagClassification
lake env leanchecker --fresh MetaGrowth.DagSmooth
lake env leanchecker --fresh MetaGrowth.DagAntichain
lake env leanchecker --fresh MetaGrowth.DagBitSpectrum
lake env leanchecker --fresh MetaGrowth.DagBits
lake env leanchecker --fresh MetaGrowth.DagSpectrum
lake build MetaGrowth
lake env lean MetaGrowth/Audit.lean
```

The audit includes the five PA proofs, their assembly, the minimum
budget theorems, the graph equivalence, the general comparison criterion,
the growth spectra, unique parsing, exact bit lengths, the square-root
counterexample, the order embeddings, the antichains, smoothing, effective
universality, both completeness results, the lattice classification,
substitution rules, finite tower bounds, restricted induction and the
segment and row counts for unrestricted substitution.
Its axiom lists are independent of any explicit hypotheses in intermediate
theorem statements.
