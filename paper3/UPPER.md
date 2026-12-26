# Paper III, Theorem 6.5 — tree proof upper bound

**Status.** Arithmetic coverage is proved in PA for the route comparisons.
The matching upper bound still requires base progressiveness. The statement
`Upper.explicit_family` is unconditional. Names below are relative to
`MetaGrowth.Hardy.PA`. The four-template result is in
[QuadraticUpper](../lean/MetaGrowth/QuadraticUpper.lean), and the reduction
to base progressiveness is in [UpperRouteCover](../lean/MetaGrowth/UpperRouteCover.lean).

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

Given the four scripts, `Upper.quadratic_upper_of_scripts` yields an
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

The proof of existence in Lean uses transfinite induction in the
metatheory. The remaining PA argument must work by progressiveness of
the totality formula. In particular, the external induction cannot be
inserted as a PA axiom.

## Proof assembly and remaining work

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

| Field | Checked derivation | Remaining input |
|---|---|---|
| `peak` | [UpperPeak](../lean/MetaGrowth/UpperPeak.lean) uses progressiveness at ordinal zero and one, then equality substitution at $0+0$. | None for the guarded system |
| `fall` | [UpperJumpOut](../lean/MetaGrowth/UpperJumpOut.lean) and [UpperFall](../lean/MetaGrowth/UpperFall.lean) instantiate a jump at base ordinal zero and transfer the result from code $2i$ to code $2(i+1)$. | None for the guarded system |
| `initial` | [UpperInitial](../lean/MetaGrowth/UpperInitial.lean) derives both polarities and transports unpolarized progressiveness. | A PA proof of `baseProgress` |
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

### Remaining PA proof of base progressiveness

Write $l$ for `Routes.lang Routes.records`. The only hypothesis of
`Routes.minimum_of_base Routes.records` is

```lean
PAProves (baseProgress (Routes.lang Routes.records))
```

Here $A(a)$ says that every input has an output and a history below
a common bound. The target is the universal closure of
$D(a)\to((\forall z\,(L(z,a)\to A(z)))\to A(a))$.
[UpperBaseCases](../lean/MetaGrowth/UpperBaseCases.lean) derives this
formula from the following five fields of `Routes.Base.Closure l`.
Each field requires an actual PA proof of the indicated formula.

| Field | Arithmetic formula | Open construction |
|---|---|---|
| `classify` | `splitCases` | Give the empty case, a zero head with a lower tail, or a certified step to a lower code for every input. |
| `zero` | `leafRun` | Build the evaluation certificate for code 1, the empty expression. |
| `extendRun` | `addCopy` | From totality at the tail and a run on $i$ copies, construct a run on $i+1$ copies. |
| `successorRun` | `finishCopies` | Package the run on $x+1$ copies into the successor computation at input $x$. |
| `limitRun` | `liftStep` | Combine a certified fundamental step and the run at its target into the required root computation. |

`Base.iter_induction` uses the PA induction axiom on the number of copies.
`Base.progress_pa` combines all three cases. `Base.minimum` and
`Base.upper` still depend on the five proofs.

[UpperRouteModel](../lean/MetaGrowth/UpperRouteModel.lean) proves that
every checked step at a denoting input admits a lower edge in the
standard model. This includes the repeated-copy and nested-step cases.
[UpperClassify](../lean/MetaGrowth/UpperClassify.lean) proves
`Standard.splitCases_sat` for the precise classification formula by
packing a single fundamental step, without invoking Hardy totality.
This checks compatibility with the history checker. It leaves the
internal derivation of `classify` open.

## Reproduction

From `lean/` with the pinned toolchain and Mathlib dependencies available,
run the following commands.

```sh
lake build MetaGrowth.UpperClassify
lake build MetaGrowth
lake env lean MetaGrowth/Audit.lean
```

The axiom audit checks dependencies. Explicit hypotheses such as
`PAProves` remain visible in theorem types even with a clean audit.
