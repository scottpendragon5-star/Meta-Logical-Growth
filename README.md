# Meta-Logical Growth Theory

This repository contains a series of eleven working papers on *growth envelopes* and
*optimal translation costs* of description systems for natural numbers, together with a
Lean 4 formalization of parts of the series.

A description system assigns values to strings. Its growth envelope $G(n)$ is the largest
value describable within length $n$. The optimal translation cost $\tau(n)$ from one system to
another is the worst-case length needed to redescribe, in the target system, a value that has
a description of length $n$ in the source. The papers compare these invariants for machine
systems with oracles (Paper I), set-theoretic definitions (Paper II), proofs in arithmetic
(Paper III), operations on oracles (Paper IV), and the Fish 4 function and finite
Lévy ranks (Paper V), infinite-time programs, iterated queries and Loader's
proof search (Paper VI), the semantics of Fish 7 (Paper VII), BIG FOOT
and rank-bounded naming (Paper VIII), Bashicu matrices (Paper IX),
recursive compression (Paper X) and proof budgets for seed segments
in second-order arithmetic (Paper XI).

## Status

These are **working drafts**. They have not been peer-reviewed. Several sections, and the
Lean development, were drafted with AI assistance, as each paper explains in its disclosure
section. Results that are only proved on paper have not been checked by an independent
expert. Each paper states which of its parts are machine-checked, and which sources were
checked in the original and which only through secondary literature.

## Papers

| File | Title | Pages |
|:--|:--|:--:|
| [`paper1/paper1.pdf`](paper1/paper1.pdf) | Paper I: *Growth Envelopes and Optimal Translation Costs for Positive, Negative and Limit Descriptions of Integers* | 40 |
| [`paper2/paper2.pdf`](paper2/paper2.pdf) | Paper II: *Definability Envelopes, Projective Complexity, and Forcing Absoluteness* | 19 |
| [`paper3/paper3.pdf`](paper3/paper3.pdf) | Paper III: *Proof-Budget Growth Envelopes and Value-Preserving Translation under Reflection* | 27 |
| [`paper4/paper4.pdf`](paper4/paper4.pdf) | Paper IV: *Meta-Operations on Oracles and the Observables That See Them* | 20 |
| [`paper5/paper5.pdf`](paper5/paper5.pdf) | Paper V: *The Fish 4 Function and the Lévy Hierarchy of Definability Envelopes* | 6 |
| [`paper6/paper6.pdf`](paper6/paper6.pdf) | Paper VI: *Infinite-time programs, iterated grounded queries and proof budgets in Loader's construction* | 12 |
| [`paper7/paper7.pdf`](paper7/paper7.pdf) | Paper VII: *A Semantics for Fish 7* | 7 |
| [`paper8/paper8.pdf`](paper8/paper8.pdf) | Paper VIII: *BIG FOOT and Rank-Bounded Naming* | 7 |
| [`paper9/paper9.pdf`](paper9/paper9.pdf) | Paper IX: *Description Efficiency of Bashicu Matrices* | 7 |
| [`paper10/paper10.pdf`](paper10/paper10.pdf) | Paper X: *Recursive compression of numerical descriptions* | 6 |
| [`paper11/paper11.pdf`](paper11/paper11.pdf) | Paper XI: *Proof budgets for Bashicu seed segments* | 7 |

**Paper I** studies five machine systems relative to an oracle $X$: halting programs relative
to $X$ and $X'$, max and min approximations, and co-singleton enumerations. It determines all
twenty translation costs between them up to a constant input shift and identifies their
Turing degrees. Some of these degrees depend on the universal machine. Paper I also treats the
arithmetical hierarchy, the oracles needed to compute translation maps, and Busy Beaver
functions relative to random and generic oracles. All lower bounds come from one abstract
missing-value diagonalization principle.

**Paper II** studies the envelope $R^{\mathrm{set}}_{\Sigma_1}$ of Lévy-$\Sigma_1$ definitions
in set theory. The envelope is absolute between $V$, its inner models and its set-forcing
extensions. It is linearly equivalent to the envelope of lightface $\Sigma^1_2$ singletons, and
the sets computable from every upper bound are exactly the hyperarithmetic sets. One level up,
the Lévy-$\Sigma_2$ envelope can be changed by ccc forcing.

The [Paper II note on Q10](paper2/Q10Records.pdf) ([source](paper2/Q10Records.tex))
shows that the formula codes appearing before the first event reaching
$R(n)-1$, taken across all budgets, have the degree of lightface
$\Sigma^1_2$ truth. It also gives a limitation on using approximate records
and two codings with bounded overhead over fixed-width spelling that
disagree on whether the envelope computes Kleene's $\mathcal O$.

For the original lengths, the joint lower cuts of $R$ and $\tau$ are
strictly below $S$ under weak truth-table reducibility, even with a fixed
lightface $\Delta^1_2$ auxiliary oracle. Section 3 gives a lower bound
on adaptive rounds of threshold queries. Section 4 constructs a linear
recoding that attains this bound up to linear rescaling and has Turing
degree $\deg_T(S)$. Both Turing questions about the original numerical
envelope remain open.

**Paper III** studies the proof-budget system $S^P_T$, in which a number is described by a
bounded formula $\delta$ together with a $T$-proof of $\exists x\,\delta$. The value is the
least witness, and the cost is the total length. Totality of the envelope is equivalent to
uniform $\Sigma_1$ reflection, and the paper estimates the translation cost across the
reflection boundary. For Peano arithmetic, with a concrete Hilbert calculus, the budget needed
for values $\ge F_{\varepsilon_0}(n)$ is $\Theta(n^2)$, so
$G^P_{\mathrm{PA}}\approx_{\mathrm{Lin}}F_{\varepsilon_0}(\lceil\sqrt n\,\rceil)$.

The [Paper III addendum](paper3/dag.pdf) ([source](paper3/dag.tex)) studies
Question 9.3 for DAGs sharing raw terms and formulas. If each syntax vertex
can serve at most $b$ proof lines, it derives a structural budget of
$\Theta(n+n^2/b)$, from quadratic for within-line sharing to linear for global
sharing. For a positive nondecreasing cap $f(d)$ on a graph of $d$ records,
the [general sharing function theorem](paper3/UPPER.md#general-sharing-functions)
gives a minimum budget within constant factors of the least $t\ge n$ with
$t f(t)\ge n^2$. Power caps $\lfloor d^\alpha\rfloor$ give a
[strict growth spectrum](paper3/UPPER.md#the-growth-spectrum)
with $G_\alpha(L)\approx_{\mathrm{Lin}}F_{\varepsilon_0}(\lfloor L^{(1+\alpha)/2}\rfloor)$.
The addendum also compares signed relative references and fixed-width addresses.

**Paper IV** compares two observables of an oracle, the execution envelope
$\mathrm{BB}^X$ and the semantic envelope of arithmetic with a predicate for $X$. It asks
which meta-operations (the Turing jump and the $\omega$-jump) they can see. It characterizes
the oracles invisible to each observable in terms of randomness, genericity and domination.

**Paper V** ([source](paper5/paper5.tex)) proves that the Fish 4 generator
is hyperarithmetic by giving an arithmetically specified table of all finite
operator words. Under explicit inflation and simulation assumptions its
Turing degree is that of the iterated jump at $\omega^{\omega+1}\cdot63$.
For each fixed positive Lévy rank $k$, the next rank describes $R_k(n)$
in $O_k(\log(n+2))$ symbols. A finite-order bound handles rank zero.
These results compare functions and do not establish a numerical ranking
of fixed contest entries.

The [Paper V addendum](paper5/Extensions.pdf) ([source](paper5/Extensions.tex))
studies real-oracle iterations at a fixed Lévy rank, proof budgets for
Friedman's tree and simple subcubic graph sequences, and the two-way
cost of translating combinator terms and binary programs. For either
$H=\mathrm{TREE}$ or $H=\mathrm{SSCG}$, it gives the eventual bound
$H(k+4)\ge F_{\varepsilon_0}(\lfloor H(k)/256\rfloor)$.
It distinguishes ordinary SKI from an explicit well-founded query
semantics for $\Xi$ and identifies the forcing boundary for the oracle
hierarchies. The proof-budget estimates concern PA threshold costs and
lower bounds for a specified trace certificate.

The [independent checks](paper5/audit/README.md) derive the stronger
amplification hypothesis $64n\le H(k)$ for $n\ge3$ and verify the
operational rules for grounded queries. They separate the Lean proofs
from the embedding arguments and include a finite subdivision search.

**Paper VI** ([source](paper6/paper6.tex), [verification](paper6/README.md))
interleaves stratified query envelopes with hyperjump Busy Beavers below the
infinite-time Busy Beaver. It computes two-way description costs along this
hierarchy and converts between program bits and ordinary states. For Loader's
construction it compares stream length with a normalized proof budget allowing
local sharing. An [independent Python model](paper6/check_loader.py) checks the
30,418 returns of the initial call on 99. The paper specifies the accumulator
convention and distinguishes the first call from the full five-call entry.

**Paper VII** ([source](paper7/paper7.tex), [verification](paper7/README.md))
gives an explicit typed Fish 7 construction using a single satisfaction
relation. It proves a lower bound by finite oracle iterations and a
fixed-input comparison under stated coding assumptions. It also separates
the construction from literal equality with the identity-seeded ordinal
recursion. The [higher types](paper7/Fish7.lean) and
[model-relative semantics](paper7/Semantics.lean) are checked in Lean.

**Paper VIII** ([source](paper8/paper8.tex), [verification](paper8/README.md))
separates a self-referential reading of BIG FOOT from an interpretation
using earlier constants and parameters of lower rank. The latter enumerates
elementary ranks and recovers first-order truth with assignments. An
[explicit formula](paper8/witness.mjs) gives a fixed-input comparison with
Paper VII. The [Lean proofs](paper8/PaperVIII.lean) characterize which objects
can be named at bounded quantifier rank. The paper also tests two truth
levels without assuming either is the historical Little Bigeddon predicate.

**Paper IX** ([source](paper9/paper9.tex), [verification](paper9/README.md))
determines the maximum output of standard BM4 at each character budget
in two specified spellings, with the counter incremented before expansion.
It gives exact worst-case costs for replacing a repeated-row abbreviation
by any literal description of the same value. A [generator](paper9/winner.mjs)
prints a maximizing word without evaluating the number it names.

**Paper X** ([source](paper10/paper10.tex), [verification](paper10/README.md))
lets an expression supply the height of a BM4 seed. It determines the maximum
output and the exact cost of translating between nesting depths, including
the union over all finite depths. The first missing value stays the same
at every depth even as the maxima separate under affine rescaling.
The general proof gives sufficient conditions on a numerical language and
its operations. A separate theorem treats trees with several arguments.

**Paper XI** ([source](paper11/paper11.tex), [verification](paper11/README.md))
uses a modified compiler from second-order arithmetic to bound the height
of the BM4 seed segment covered by a provably well-founded order. The bound
depends on the largest local charge, the proof depth and the comparison
rank. The paper relates outputs of Paper X to lower bounds on normalized
proof lengths. With a budget on the comparison formula alone, the worst
minimum length of a safe proof grows like Busy Beaver under affine rescaling.

Paper I introduces the definitions of growth envelopes and translation costs used throughout the series.

### Building the papers

Each paper is a single LaTeX file. Run `pdflatex` twice in the paper's directory, for example:

```
cd paper1
pdflatex paper1.tex
pdflatex paper1.tex
```

## Lean formalization

### The `lean/` project

The project uses Lean 4.35.0 and Mathlib v4.35.0. It contains no `sorry`.

```
cd lean
lake exe cache get                      # optional: download prebuilt Mathlib
lake build
lake env lean MetaGrowth/Audit.lean     # prints the axioms used
```

The audit prints only `propext`, `Classical.choice` and `Quot.sound`.

| File | Contents |
|:--|:--|
| `MetaGrowth/Basic.lean` | Description systems, the envelope `G`, `Missing`, the optimal translation cost `tau`, input-shift equivalence. Paper I, Proposition 2.3 and the abstract diagonalization Theorem 2.4 (`diag_lower`, `diag_upper`, `diag_shiftEquiv`). The construction for (M1) and its inheritance by subsystems. |
| `MetaGrowth/Corollaries.lean` | Abstract form of Paper I, Corollary 6.4: $\tau(n)\le a\log(G(n)+1)+b$. |
| `MetaGrowth/PropF.lean` | Description systems built from description languages, and an oracle example with $G_A\approx_{+O(1)}G_\emptyset$ and $G_A\equiv_T A$. |
| `MetaGrowth/Jump.lean` | Computing the halting problem from a pointwise upper bound of the time Busy Beaver function (unrelativized form of Paper I, Lemma 3.2(4)). The common lower cone lemma (Paper II, Lemma 1.2), allowing computable argument changes and finitely many exceptions. |
| `MetaGrowth/Matrix.lean` | Paper I, Lemma 2.6: monotonicity of translation costs and envelopes, and infinitude of hard values. |
| `MetaGrowth/Histories.lean` | The combinatorial core of Paper I, Lemma 4.6 (witness absorption). |
| `MetaGrowth/MinToCo.lean` | Paper I, Theorem 3.14(2): machine dependence of $\tau_{\mathrm{Min}\to\mathrm{Co}}$, at the level of output sets. Computability and degree computations are not formalized. |
| `MetaGrowth/Hardy.lean` | Paper III, Lemma B.1(a)–(h): fundamental sequences on Cantor normal forms, the relations $\preceq_n$ and $\lhd_n$, Hardy functions $\mathsf H_\alpha$ and $F_\alpha=\mathsf H_{\omega^\alpha}$. |
| `MetaGrowth/OmegaCalc.lean` | Paper III, Lemmas B.2, B.3 and B.5–B.7: controlled infinitary derivations with the rules (Ax), (∧), (∨), (∀), (∃), (Cut) and (Grow); inversion, reduction, cut elimination, bounding, and the ordinal comparison used for Proposition 6.3. |
| `MetaGrowth/PAEmbed.lean` | Embedding with separate bounds for proof size and cut rank (`embed_of_rank`), and the witness bound of Paper III, Proposition 6.3 (`PA_upper`). |
| `MetaGrowth/Trimming.lean` | Paper III, Appendix C. Trimming, substitution and rank estimates on the syntax used in `PAEmbed.lean`. |
| `MetaGrowth/Quadratic.lean` | Paper III, Theorem 6.5, lower bound. `quadratic_lower` combines proof trimming, embedding, cut elimination and ordinal comparison to bound a witness. |
| `MetaGrowth/QuadraticUpper.lean` | Paper III, Theorem 6.5, [weighted tree proof](paper3/UPPER.md). An explicit sentence family with a verified witness threshold and an unconditional quadratic lower bound. |
| `MetaGrowth/UpperCover.lean` | The four Hilbert templates reduced to two fixed arithmetic proofs. The peak and descent are verified. |
| `MetaGrowth/UpperRouteCover.lean` | PA derivation of arithmetic coverage for certificate-based comparisons, including the tower case. |
| `MetaGrowth/UpperBaseCases.lean` | Derivation of base progressiveness from five fixed local PA proofs, including a PA induction on the copy count. |
| `MetaGrowth/UpperClassify.lean` | Standard-model verification of the case split and the lower edges needed for fundamental steps. |
| `MetaGrowth/PAModel.lean` | Completeness for the Hilbert system of PAEmbed, with equality and bounded quantifiers. |
| `MetaGrowth/PAEncode.lean` | Exact divisibility tables for definable predicates on bounded intervals in countable PA models. |
| `MetaGrowth/PAClassify.lean` | The last of the five PA proofs, using induction on copy count and numerical notation codes. |
| `MetaGrowth/QuadraticBudget.lean` | Paper III, Theorem 6.5 for weighted trees. `Upper.quadratic_budget` proves the two-sided estimate with no proof hypotheses. |
| `MetaGrowth/Polar.lean` | Paper III, Lemma A.2. Semantic checks of the two polarity identities and the selector block. |
| `MetaGrowth/Dag.lean` | Paper III addendum. Lower bounds for decoded DAGs, including bounded sharing, and the syntax of the shared Gentzen jumps. |
| `MetaGrowth/DagBudget.lean` | Unrestricted structural DAGs. Explicit operand and line addresses, a linear minimum budget and separation from the weighted tree minimum. |
| `MetaGrowth/DagBounded.lean` | Uniform two-sided minimum budget for every finite positive sharing cap. |
| `MetaGrowth/DagWiring.lean` | Equivalence with one concrete choice of operand addresses and marked line roots. |
| `MetaGrowth/DagGeneral.lean` | General sharing functions. Uniform budget bounds, envelope calibration, comparison criterion and a discontinuous cap. |
| `MetaGrowth/DagSpectrum.lean` | Size-dependent sharing, affine growth comparison, strict separation and an infinite chain. |
| `MetaGrowth/DagBits.lean` | Minimum bit lengths for signed relative and fixed-width absolute references, including a prefix code for physical tables. |
| `MetaGrowth/DagBitSpectrum.lean` | General bit budgets, envelope comparison, interleaved power spectra and a counterexample for square-root sharing. |
| `MetaGrowth/DagOrder.lean` | Order embeddings of inclusion modulo finite differences, its product with two reference formats, and every countable partial order. |
| `MetaGrowth/DagAntichain.lean` | Incomparable envelopes, executable sharing rules for an infinite antichain, and an antichain indexed by all binary sequences. |
| `MetaGrowth/DagSmooth.lean` | Smoothing sharing caps, the sharp inverse-scale bound and preservation of all growth degrees. |
| `MetaGrowth/DagEffective.lean` | Uniformly computable unit-step caps realizing computable partial orders. |
| `MetaGrowth/DagSigma.lean`, `DagComplete.lean` | The comparison upper bound and a many-one complete family using bounded program evaluation. |
| `MetaGrowth/DagLattice.lean`, `DagBoolean.lean` | The bounded distributive lattice of realized degrees, its endpoints and its internal Boolean sublattice. |
| `MetaGrowth/DagClassification.lean` | Completeness of equality of degrees on the same family. Imports all six effective and algebraic modules. |
| `MetaGrowth/PredicateRule.lean`, `PredicateBudget.lean`, `PredicateLibrary.lean` | Iterated unary predicate substitution, the general bounds and the quadratic fixed-library theorem. |
| `MetaGrowth/Fragments.lean`, `FragmentBudget.lean`, `FragmentFixed.lean` | Syntactic induction levels, trimming, finite tower budgets and fixed-fragment estimates. |
| `MetaGrowth/FragmentLibrary.lean` | Combines bounded substitutions with restricted induction. |
| `MetaGrowth/PredicateUniform.lean`, `PredicateLimits.lean` | Uniform superlinear lower bounds for proof-dependent arithmetic bodies and two limitations of the height argument. |
| `MetaGrowth/PredicateTradeoff.lean`, `PredicateNecessity.lean`, `PredicateJoint.lean` | Unrestricted substitution, lower bounds at fixed nesting and necessary conditions for linear cost. |
| `MetaGrowth/Audit.lean` | Prints the axioms used by the main theorems. |

### Standalone files

These files import only the Lean standard library and are checked on their own:

```
lean +leanprover/lean4:v4.35.0 paper2/Q10Kernels.lean
lean +leanprover/lean4:v4.35.0 paper2/Q10Records.lean
lean +leanprover/lean4:v4.35.0 paper3/Q83Syntax.lean
lean +leanprover/lean4:v4.35.0 paper5/PaperV.lean
lean +leanprover/lean4:v4.35.0 paper5/Extensions.lean
lean +leanprover/lean4:v4.35.0 paper6/PaperVI.lean
lean +leanprover/lean4:v4.35.0 paper9/PaperIX.lean
lean +leanprover/lean4:v4.35.0 paper10/PaperX.lean
```

| File | Contents |
|:--|:--|
| `paper2/Q10Kernels.lean` | The finite combinatorial steps of Paper II, Sections 8–11 (Remark 11.4): the König step, the slot lemma for an abstract machine, and the record values. |
| `paper2/Q10Records.lean` | Elementary steps of the Q10 note, including the event cutoff, coding overhead, adaptive replay, round inequality and mask encoding. |
| `paper3/Q83Syntax.lean` | Independent check of the syntactic lemmas for the first four layers of each line. The integrated proof in `Quadratic.lean` also preserves the fixed basic axioms. |
| `paper5/PaperV.lean` | The Fish 4 table, uniqueness, tail inequalities and numerical separation and translation arguments under explicit hypotheses. |
| `paper5/Extensions.lean` | Agreement of well-founded tables, block sizes, depth preservation, threshold transfer and elementary properties of the outcome rules. |
| `paper6/PaperVI.lean` | Abstract cost inequalities, the iterated logarithm of the accumulator, a finite recurrence and the initial height given the length and record bounds. |
| `paper9/PaperIX.lean` | Counter amplification and binary budget optimization under the passage, monotonicity and candidate hypotheses of Paper IX. |
| `paper10/PaperX.lean` | Abstract single-parameter recurrence, exact translation costs, stabilization and conditional separation. |

Paper VIII uses the mathlib environment in `lean/`. See the
[Paper VIII instructions](paper8/README.md) for the proof and syntax checks.

Paper XI uses a separate pinned checkout of
[z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c)
with Lean 4.33.0-rc1. The [verification instructions](paper11/README.md)
cover the compiler, comprehension, embedding and normalized height bounds.

### Scope of the formalization

In Paper III, `quadratic_lower` applies to a proof of a bounded existential sentence
in the specified Hilbert calculus. If the proof has $L$ syntax-tree nodes, $n\ge 32$
and $128L\le n^2$, there is a witness strictly below $F_{\varepsilon_0}(n)$. The paper
deduces $\operatorname{bud}(n)>n^2/128$ by comparing node and symbol counts and taking
the least witness. To build the Paper III modules and addendum, run `lake build MetaGrowth.DagClassification MetaGrowth.PredicateJoint` in `lean/`.

For the weighted tree format, `Upper.quadratic_family` supplies proofs of
the explicit sentences at cost at most $An^2$ for $n\ge1$.
`Upper.quadratic_budget` proves that for $n\ge32$ the minimum $k$ over
all qualifying descriptions satisfies $n^2<128k$ and $k\le An^2$ for a
fixed $A$. The [formalization notes](paper3/UPPER.md) describe the
cost measure, the route certificates and the five arithmetic proofs.

For the [DAG addendum](paper3/dag.pdf), `Dag.linear_budget` proves that
the minimum structural cost $k$ satisfies $n<2k+4$ and $k\le An$ for
$n\ge 1$. The graph stores an address for each operand and proof line.
Structural cost counts vertices, line records and binary variable labels.
`Dag.tree_separation` rules out every affine bound on the tree minimum
in terms of this graph minimum. See the [proof notes](paper3/UPPER.md#unrestricted-sharing).
Lean also verifies the bounded-use theorem and the general sharing function
theorem. The power spectrum follows for all positive indices using integer
powers and rational upper bounds. All rational rates are covered.
The interpretation by real infima remains a paper argument.

For the [bit budgets](paper3/UPPER.md#bit-budgets), `Dag.Bits.stream_budget` minimizes
the length of an actual bit string. With $f=n+\lfloor n^2/b\rfloor$, signed
relative references give $\Theta(f)$ and absolute references of fixed width
give $\Theta(f\log(n+2))$. Both estimates are uniform in $b\ge1$.

When the cap depends on the physical table size, the
[general bit theorem](paper3/UPPER.md#size-dependent-bit-budgets)
gives a different prediction. For $b(d)=\lfloor d^{1/2}\rfloor$, the
fixed-width minimum is $\Theta(n^{4/3}(\log(n+2))^{2/3})$. Spare zero
records increase the cap while adding no reference fields. The bit
spectra strictly interleave for every pair of separated power exponents.

[Sections 10 and 11](paper3/dag.pdf#page=10) exhibit sharing caps whose
growth degrees realize $\mathcal P(\mathbb N)/\mathrm{Fin}$ under
inclusion modulo finite sets. With both bit formats they realize its
product with the two-element chain. [The formalization](paper3/UPPER.md#incomparable-envelopes)
also gives a countable antichain with computable caps, an antichain
indexed by all binary sequences with unrestricted caps, and a simultaneous
realization of every countable partial order in all three formats.
[Section 12](paper3/dag.pdf#page=12) proves that the entire spectrum
persists when caps increase by at most one per record. The optimal
uniform multiplier for the inverse scales under this
[smoothing operation](paper3/UPPER.md#smoothing-sharing-caps) is the golden ratio.

[Sections 13 and 14](paper3/dag.pdf#page=13) show that every computably
presented partial order embeds via uniformly computable unit-step caps.
On one such family, comparison and equality of degrees are both
$\Sigma^0_2$-complete under computable many-one reductions in each format.
The [formal statements](paper3/UPPER.md#effective-orders-and-comparison)
specify the index model. In each format the full degree lattice is
bounded and distributive. Its only complemented elements are its endpoints,
yet it contains a copy of the Boolean lattice $\mathcal P(\mathbb N)/\mathrm{Fin}$
strictly between them.

[Sections 15–22](paper3/dag.pdf#page=15) extend the calculus to a unary
predicate substitution rule and restrict the induction schema to
syntactic arithmetic fragments. A fixed finite list of arithmetic
replacements preserves quadratic tree cost, even with unlimited reuse.
Even if each proof chooses its own arithmetic bodies without a size
limit, [Theorem 19](paper3/dag.pdf#page=18) gives a uniform
$\Omega(n^{4/3})$ lower bound on tree cost.
When bodies may themselves contain the predicate letter, the known
bounds are linear below and quadratic above.
[Theorems 20 and 22](paper3/dag.pdf#page=20) give necessary conditions
for linear cost. The number of substitution rows with positive predicate
depth must be $\Omega(\log n)$. Even after ignoring any fixed number
of rows in the count, one dependency segment must retain both
$\Omega(\log\log n)$ such increments and $\Omega(n)$ total depth.
[The finite tower theorem](paper3/UPPER.md#restricted-induction)
separates input, target height and induction level. The sharp asymptotic
for a fixed $\mathrm I\Sigma_k$ at $F_{\omega_k}(n)$ remains open.

The following arguments are on paper only:

- The construction of the machine systems and the forbidding arguments of Paper I.
- The arithmetization, and the relativized Busy Beaver lemmas.
- The set theory of Paper II.
- In Paper III, the transfer from weighted tree costs to the paper's symbol counts and other proof systems.
- Paper IV.
- The real coding, oracle degree arguments, partial satisfaction and formula constructions of Paper V, and the ordinal, embedding, machine and forcing arguments in its addendum.
- The machine simulations, hyperjump interpretation, proof language and correspondence with Loader's source in Paper VI.
- The truth-class and reflection arguments, numeral templates, translation from the duel syntax, expression tree and cofinal-sequence example in Paper VII.
- The class semantics, interpretation of the generated formulas and fixed-input inequalities in Paper VIII.
- The BM4 interpretation of the passage hypotheses, decimal optimization, literal recoding and machine comparisons in Paper IX.
- The BM4 specialization, parity calculation and several-argument tree theorem in Paper X.
- The estimates in written symbols, uniform comparison construction and formula-budget results in Paper XI.

The Lean definitions (for example the Hilbert calculus and its length measure in
`PAEmbed.lean`) have been checked against the papers' conventions only by the authors.

## License

- The papers (the `.tex` and `.pdf` files in `paper1/`–`paper5/`) and this README are licensed
  under the [Creative Commons Attribution 4.0 International License](LICENSE-CC-BY-4.0)
  (CC BY 4.0).
- The Lean code (`lean/`, `paper2/*.lean`, `paper3/Q83Syntax.lean`, `paper5/*.lean`) is licensed under
  the [Apache License, Version 2.0](LICENSE-APACHE).

## Notes

The disclosure sections of the papers mention unpublished AI-assisted research notes and
internal reviews. They are not part of this repository. The Paper XI Lean
module is generated from the included template and the external sources
identified in its verification instructions.
