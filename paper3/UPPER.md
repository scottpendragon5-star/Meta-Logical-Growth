# Paper III, Theorem 6.5 — tree proof upper bound

**Status.** The matching upper bound is conditional on two fixed proofs
in PA. The statement `Upper.explicit_family` is unconditional. All names
below are relative to `MetaGrowth.Hardy.PA`. The statement for four
templates is in [QuadraticUpper](../lean/MetaGrowth/QuadraticUpper.lean).
The reduction to two proofs is in [UpperCover](../lean/MetaGrowth/UpperCover.lean).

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
| `rise` | [UpperRise](../lean/MetaGrowth/UpperRise.lean) and [UpperSegments](../lean/MetaGrowth/UpperSegments.lean) derive the compact step from an ordinary jump and prove the latter by induction on a stage number. | A PA proof of `Segments.coverage` |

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
The raw guards $d,t,r$ must eventually implement the notation domain,
the lower comparison and the comparison with $b+\omega^a$. The wrapper
makes three properties available by definition.

- The domain includes code 1 and every even number.
- Code 1 has no predecessors. The predecessor test at code 0 is equality
  with code 1. Other lower comparisons use $t$.
- The upper comparison includes the case $b=1$, $a=2i$, and the tested
  notation below code $2(i+1)$. All other cases rely on $r$.

These conventions explain why `peak` and `fall` require no arithmetic
hypotheses. They do not establish progressiveness or coverage for
arbitrary raw guards. In particular, the history checker accepts
noncanonical codes. A domain of canonical notations would avoid treating
two different codes of one ordinal as equal in the base case below.

### The two open arithmetic obligations

Choose the same $d,t,r$ for both proofs and a formula $C(z,i,s)$ for
membership in a stage of a sequence of initial segments. Write $D,L,R$
for the wrapped guards. The target hypotheses of `Upper.minimum_of_cover`
are exactly

```lean
PAProves (baseProgress (system d t r))
PAProves (Segments.coverage (system d t r) w)
```

Here $w$ is the syntax of $C$. The predicate `PAProves` requires an actual
nonempty `Proof PAax` ending with the indicated formula.

1. **Base progressiveness.** Let $A(a)$ assert that for every input the
   concrete history checker has an output and a history beneath a common
   bound. Derive $D(a)\to((\forall z\,(L(z,a)\to A(z)))\to A(a))$
   universally in PA. This requires internal arithmetic for constructing
   and extending certificates. The external existence proof above does
   not discharge this obligation.
2. **Coverage.** For $D(a)$ and $R(y,b,a)$, show that $L(y,b)$, or
   $D(b)$ and $b=y$, or $y$ occurs in a stage of a suitable sequence.
   A suitable sequence starts inside $L(-,b)$. Each member $z$ of stage
   $i+1$ either belongs to stage $i$ or satisfies $R(z,c,e)$ for some
   $L(e,a)$ with $L(-,c)$ included in stage $i$. The Lean formula uses
   the classical contrapositive with free parameters $y,b,a$ at indices
   0, 1, 2. `Segments.coverage_independent` verifies independence of the
   predicate argument.

The induction formula in `Segments.induction_line` asserts that every
member of stage $i$ satisfies the previous predicate. With the two
arithmetic inputs, `Upper.upper_of_cover` yields the quadratic upper
bound and `Upper.minimum_of_cover` yields the two-sided estimate.

The three unused guards in `History.concrete` are placeholders solely for
projecting the output matrix. They are absent from that matrix. No claim
is made that those placeholders satisfy the arithmetic obligations.

## Reproduction

From `lean/` with the pinned toolchain and Mathlib dependencies available,
run the following commands.

```sh
lake build MetaGrowth.UpperCover
lake build MetaGrowth
lake env lean MetaGrowth/Audit.lean
```

The axiom audit checks dependencies. Explicit hypotheses such as
`PAProves` remain visible in theorem types even with a clean audit.
