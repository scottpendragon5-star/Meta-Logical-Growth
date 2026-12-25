# Paper III, Theorem 6.5 — tree proof upper bound

**Status.** The matching upper bound remains conditional on four PA proof
templates. The statement `Upper.explicit_family` is unconditional. All
names below are relative to `MetaGrowth.Hardy.PA`. The theorem statements
are in [QuadraticUpper.lean](../lean/MetaGrowth/QuadraticUpper.lean).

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

The open target is to construct three arithmetic guards for the notation
domain, the lower comparison and the comparison with $b+\omega^a$,
and provide a term of the following type for those guards.

```lean
Upper.Templates (History.language domain left right)
```

[UpperTemplates](../lean/MetaGrowth/UpperTemplates.lean) specifies all
four fields. Each requires a fixed tree of allowed Hilbert steps with
uniform bounds on inserted lines, including the intermediate formulas.

| Field | Required derivation |
|---|---|
| `initial` | Prove the polarity invariant and progressiveness of the base totality formula for the concrete checker. This includes PA-internal coding and closure of histories. |
| `rise` | From those invariants for an arbitrary two-slot predicate, derive them for one compact jump. This includes the internal selector equivalences and Gentzen's progressiveness argument. |
| `peak` | Derive the positive predicate at the code of ordinal one from the state at the highest level. |
| `fall` | From the current state and the next jump at code $2i$, derive the current predicate at code $2(i+1)$. |

The three unused guards in `History.concrete` are placeholders solely for
projecting the output matrix. They are absent from that matrix. No claim
is made that those placeholders satisfy the template requirements.

## Reproduction

From `lean/` with the pinned toolchain and Mathlib dependencies available,
run the following commands.

```sh
lake build MetaGrowth.QuadraticUpper
lake build MetaGrowth
lake env lean MetaGrowth/Audit.lean
```

The axiom audit checks dependencies. Explicit hypotheses such as
`Templates` remain visible in theorem types even with a clean audit.
