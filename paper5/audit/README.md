# Independent checks of amplification and grounded queries

Scope: [Paper V addendum](../Extensions.tex), specifically “Four extra
labels or vertices” and “Grounded outcomes”, as of `d0afe02`.
These are independent derivations and executable checks in the same
repository. They do not constitute external peer review. Neither Lean file
imports [Extensions.lean](../Extensions.lean).

| Claim | Result | Evidence |
|---|---|---|
| Amplification for TREE and SSCG | Valid under the stated embeddings, even with $64n$ in place of $256n$ | Embedding proofs below, [Lean budget and descent](Amplification.lean), [finite search](check.py) |
| Grounded outcome is a partial function, equivalent to well-founded actual calls | Valid | [Lean operational model](Xi.lean), including nontermination and an ungrounded term |
| Lightface $\Pi^1_1$ outcome relation and complete finite-output domain | Valid for the specified strict query semantics | Effective coding and reduction below, on paper |
| Identification with every possible interpretation of the historical $\Xi$ | Not established | The choice of full normalization and the handling of queries matter |

The Lean results do not formalize graph topology, the full embedding
theorems, descriptive set theory or the compiler. No fixed-input
comparison with Rayo's function is inferred.

## 1. Amplification

Use $L=H(k)$, where $H$ denotes either maximum length. Indices begin at
one. The argument needs a bad prefix of length $L$ and works for any
such prefix. It does not require an algorithm computing a maximum.

**Conventions.** TREE uses nonempty rooted trees, equality of labels and
an injective map preserving binary meets, with no condition on the root
image. [Friedman's FOM 273](https://fomarchive.ugent.be/2006-March/010279.html)
prints TREE[2] = 2. Under the explicit conventions here the answer is 3.
Use a red singleton, a blue two-vertex chain and a blue singleton. After
the first singleton its label is forbidden. A second singleton would
end the sequence, while a two-vertex chain embeds in every remaining
nonsingleton. This settles both inequalities. The calculation plays
no role in amplification. For [SSCG](https://www.fomarchive.ugent.be/2006-April/010305.html)
the bound is $i+k$, the graphs are simple, possibly disconnected, with
maximum degree three. A model consists of distinct vertex images and
internally disjoint edge paths avoiding all vertex images internally.
Extra target edges may be ignored.

### Descent and size

Use [Paper III's $P,H$](../../lean/MetaGrowth/Hardy.lean) and
[its actual tower and Fe0](../../lean/MetaGrowth/OmegaCalc.lean).
Write $\mathsf H$ for Hardy evaluation, to distinguish it from $H(k)$.
For $\omega_0=1$ and $\omega_{i+1}=\omega^{\omega_i}$,

$$
F_{\varepsilon_0}(n)=F_{\omega_{n+1}}(n)=\mathsf H_{\omega_{n+2}}(n).
$$

Start at $(\omega_{n+2},n)$. At each nonzero expression take $P_x$
and increment $x$ exactly at successors. The denotation decreases by
`val_P_lt`, and `H_succ` and `H_lim` preserve the remaining result.
At zero the coordinate equals the desired value. There are exactly
$F_{\varepsilon_0}(n)-n$ increments.

The expanded exponent tree of zero is a single vertex. Children encode
the exponents with repetitions. Paper III stores the smallest exponent
first. These lists stay in canonical order. Deletion removes a smallest
zero, a successor exponent is replaced by copies of its predecessor,
and recursive descent lowers the smallest exponent. Induction inside
the changed exponent proves the same property at every level. Thus
ordinary, descending Cantor sums can be used to compare unordered trees.

Pad each leaf to depth $d=n+3$ with dummy unary vertices. `Fits` bounds
the depth of genuine vertices. At remaining depth $j+1$ the padded size
is $1+\max(j+1,\sum s_i)$, since every child contributes at least $j+1$.
At depth zero the size is one. The maximum also handles the last child
disappearing. The tower has padded size $n+4$. Removing a child never
increases this size. Replacing an exponent $\gamma+1$ by $x+1$ copies
of $\gamma$ multiplies its contribution by at most $x+1$. For descent
inside an exponent apply the same inequality there, leaving the other
children unchanged. This proves depth preservation and $s'\le(x+1)s$,
including $x=0$. See `AmpAudit.step` and `AmpAudit.start`.

### Order reflection for trees

For a genuine vertex write $a$ for the ordinal of its subtree.
Every proper descendant has smaller ordinal since $\delta<\omega^\delta$
for $\delta<\varepsilon_0$. At a mapped vertex, distinct children have
images in different immediate target branches. Otherwise their meet
would be strictly below the image of their parent. Induct on the
source subtree. Each child's ordinal is bounded first by the ordinal
at its image and then by the ordinal of its assigned branch.

For any threshold $\eta$, the number of source children of value at
least $\eta$ is therefore at most the corresponding target count.
Taking $\eta$ equal to the $j$th largest source value proves the
$j$th largest target value is at least as large, including ties.
Monotonicity of ordinal exponentiation and of addition in both
arguments gives the Cantor sum inequality. A root mapped below the
target root only strengthens the bound.

Keep the prefix unchanged. In the suffix give the new root, the genuine
unpadded tree, the $b$ leaves and the $c$ leaves four distinct fresh
labels. The last three groups are children of the root, with the ordinal
tree attached by one edge. No prefix object can enter the suffix.
The two leaf labels separately force $b\le b'$ and $c\le c'$.

### Order reflection for graphs

**Prefix cancellation.** Add a disjoint $K_4$ to every prefix graph.
In a model of $K_4\sqcup A$ in $K_4\sqcup B$ the source clique either
fills the displayed target clique or has its model in $B$. In the
second case remove that model and use its freed vertices and paths
to carry the entire portion of $A$ previously placed in the target
clique. Composition of subdivisions preserves internal disjointness.
The portions already in $B$ avoid the freed model, including all
internal vertices. This proves cancellation even for isolated vertices.

**Suffix construction.** Use a diamond $K_4-e$, joined by a bridge at a
degree-two port to the root cycle. Genuine vertices are squares, dummy
vertices triangles. For $r>0$ children attach a path of $r$ fresh
vertices at a different port, with one bridge per path vertex leading
to its child cycle. All attachments between the designated pieces are
bridges. No vertex has degree above three. There are exactly $s-1$
path vertices, so the connected core uses at most $4+4s+(s-1)$
vertices. Add $b$ disjoint triangles and $c$ isolated vertices.

**Cut argument.** Every edge of a subdivided clique or diamond is on
a cycle, hence avoids all target bridges. After deleting bridges the
only piece with two independent cycles is the diamond. A subdivided
$K_4$ needs three independent cycles, so no prefix embeds. A source
diamond must fill the target diamond by vertex and edge counts. Every
other source cycle fills a separate target cycle in the connected
core. A simple polygon contains no smaller cycle as a subgraph. A
square cannot fit a triangle, while a triangle can fit a square by
subdivision. This asymmetry is sufficient.

Contract the target diamond and each polygon to points, retaining
all path vertices. The resulting core is a tree. A simple path between
two pieces cannot make an excursion across a bridge and return, so
its projected walk, after removing consecutive repetitions, is the
unique tree path. Take a source path from the anchor to a descendant
cycle through its ancestor cycles and apply the model. Their images
occur in the same strict order on that tree path. Each padded chain
has $d+1$ cycles and target depths range from $0$ to $d$. The increasing
depths on that chain are forced to be $0,\ldots,d$. Every vertex lies
on such a chain. Distinct genuine children thus give distinct genuine
immediate children in the target. The threshold argument above applies
even if the path used to distribute the children is rearranged.

**Counters.** At equal ordinal the canonical tree and padding determine
equal core sizes. The connected source core maps into the anchored
target core, exhausting its vertices by injectivity. Outside the core
each source triangle consumes a whole target triangle. Thus $b\le b'$,
and at equality the remaining vertex count forces $c\le c'$. It would
be incorrect to demand $c\le c'$ without the equality condition.

### Stronger invariant

Assume $n\ge3$ and $L\ge64n$. At entry the allowance is $B=L+1$ for
trees and $B=L+1+k+4$ for graphs. The graph prefix fits because the
added clique costs exactly four vertices. Maintain the two inequalities

$$
16s\le B,\qquad 48(x+1)\le B .
$$

Both hold initially since $s=n+4$ and $x=n$. Freeze $B$ at block
entry, take all $0\le b\le\lfloor B/12\rfloor$,
$0\le c\le\lfloor B/4\rfloor$ in descending lexicographic order.
Every position fits since $5s+4+3b+c\le 5B/16+4+B/2\le B$ for
$B\ge48$. No earlier pair can embed into a later one. Between blocks
ordinal descent excludes embedding.

There are $N=(\lfloor B/12\rfloor+1)(\lfloor B/4\rfloor+1)$
positions. Hence $N\ge B^2/48\ge (x+1)B$. In particular
$16s'\le N$ and $48(x'+1)\le B+48\le B+N$. With final allowance
$D$, the number of new positions is exactly $D-B_{\rm initial}$.
It is at least the number of increments of $x$. Since $L\ge n$,

$$
H(k+4)\ge L+D-B_{\rm initial}\ge F_{\varepsilon_0}(n).
$$

`AmpAudit.amplificationBudget` constructs a finite `Trace` with a
strict decrease, depth check and universal rectangle bound at each
nonzero step. It proves the final length inequality for arbitrary
initial $B\ge L$. The interpretation of trace positions as a bad
sequence is the mathematical argument above. The constant 64 is
sufficient. Optimality has not been investigated.

## 2. Grounded SKI with queries

[Goucher's 2013 description](https://cp4space.hatsya.com/2013/01/06/fast-growing-4/)
specifies a test for reduction to $I$ and lower ranks for queries.
We audit the explicit completion in the addendum. Fix closed application
trees over $S,K,I,\Omega$. Search in preorder, inspecting the root
first, then the left subtree and finally the right. Stop only at a
**full** normal form. Charge one step for a contracted redex, regardless
of the length of a separate query run. No waiting step exists.

In a context $C$, a selected $\Omega\,q\,y\,z$ requests a result for
$q$ alone. Resume with $C[y]$ exactly on literal normal form $I$ and
$C[z]$ on any other normal form or grounded divergence. A query without
a result blocks the step even if $y=z$. The context does not surround
the query. This is implemented by `inspect` and `liftView`. In
particular $K\,q$ demands normalization of $q$ when no other argument
is supplied, whereas $K\,I\,q$ erases it immediately.

### Uniqueness without transfinite iteration

For a proposed answer relation $A$, let $\Phi(A)$ contain normal
forms reached by finite $A$-supported runs, and a divergence token
when every finite length has a supported run. At inconsistent $A$
arbitrary finite prefixes need not cohere. No infinite-path inference
is needed at those relations. Monotonicity follows by reusing runs.
Let $G$ be the intersection of pre-fixed relations. Monotonicity gives
$\Phi(G)\subseteq G$, then $\Phi(\Phi(G))\subseteq\Phi(G)$ and hence
$G\subseteq\Phi(G)$.

Say $A,B$ agree if whenever both answer the same term their answers
are equal. For agreeing relations, two supported steps from one term
have identical successors. Compare a terminating $A$-run of length
$m$ with any $B$-run of length $n$ from the same term. Induction on
$m$ gives $n\le m$ and equality of endpoints when $n=m$. A normal
form has no step. Otherwise the first steps agree and can be removed.
Comparison both ways rules out distinct normal forms. Taking $n=m+1$
rules out competing divergence. Thus $\Phi$ preserves agreement.

Set $P(t,a)\iff\forall b\,(G(t,b)\Rightarrow a=b)$. By definition
$P$ agrees with $G$. Consequently $\Phi(P)$ agrees with $\Phi(G)=G$,
so $\Phi(P)\subseteq P$. Minimality gives $G\subseteq P$. This proves
uniqueness without assuming it for the query relation. At $G$ all
supported prefixes of a given length agree, and arbitrary lengths
therefore give a genuine infinite run. See `compareRuns`, `preserve`
and `unique` in [Xi.lean](Xi.lean).

### Which calls must have ranks?

Write $q\prec t$ when a finite $G$-supported run from $t$ reaches a
selected query of $q$. Count the query even if its answer is missing.
Do not include discarded arguments. The Lean theorem `grounded_iff` is

$$
(\exists a\,G(t,a))\ \longleftrightarrow\ \operatorname{Acc}(\prec,t).
$$

For the forward implication use the pre-fixed candidate consisting of
grounded pairs with accessible input. Suppose a computation is supported
by that candidate. Following any finite $G$-run from the same term
preserves support for the remaining outcome by agreement. At a query
there must be a next step, so its answer belongs to the candidate.
Every immediate query is accessible, giving accessibility of the input.

Conversely induct on accessibility. Every selected query reached has
an answer by induction. For each length either a normal form has been
reached or a run of that length exists. If no normal form is reached,
all lengths exist and the term has grounded divergence. In particular,
a blocked query cannot be misclassified as a negative answer.

On this countable relation the usual rank is the supremum of child
ranks plus one **inside** the supremum, with empty supremum zero.
It strictly decreases on calls, even for an infinite ordinary run
making queries of unbounded finite ranks. Conversely any operational
run with decreasing query ranks yields a pair in $G$ by induction on
its rank, using $\Phi(G)=G$ for the run itself. This last direction
also compares independently supplied run trees with the canonical
relation, avoiding a circular definition of admissibility.

### Adversarial terms checked in Lean

Write $D=S\,I\,I$, $x_0=Q$, $x_{i+1}=I\,x_i$ and

$$
Q=S\,(S\,(S\,(K\,\Omega)\,D)\,(K\,I))\,(K\,I).
$$

| Term | Outcome |
|---|---|
| $\Omega\,(I\,I)\,I\,K$ | $I$ |
| $\Omega\,(K\,I)\,I\,K$ | $K$ |
| $D\,D$ | Grounded divergence |
| $\Omega\,(D\,D)\,I\,K$ | $K$ |
| $D\,Q$ | No grounded outcome |
| $\Omega\,(D\,Q)\,I\,I$ | No grounded outcome |
| $K\,I\,(D\,Q)$ | $I$ |

For the critical example, $D\,x_i$ reaches $Q\,x_{i+1}$ by ordinary
steps and then requests $D\,x_{i+1}$ with both continuations equal to
$K\,I\,x_{i+1}$. Excluding all pairs with inputs $D\,x_i$ gives a
pre-fixed relation, as proved in `ungrounded`. There is no need to
detect syntactically repeated terms. Treating unavailable answers as
divergence, erasing identical branches, or requiring ranks for every
syntactic subterm changes the results in the table.

### Effective complexity

Encode finite terms and runs by natural numbers. Testing a proposed
step uses arithmetic with the answer set as a parameter. The two
clauses of $\Phi$ use only number quantifiers. The definition

$$
G(t,a)\iff\forall A\,(\Phi(A)\subseteq A\ \Rightarrow\ A(t,a))
$$

is lightface $\Pi^1_1$. Existence of a finite normal form preserves
this class. Explicitly, to refute existence supply one pre-fixed set
excluding each candidate, coded as the columns of a single real.

For hardness one can obtain the required recursive trees directly.
Write the complement of any lightface $\Pi^1_1$ set as
$\exists f\,\forall j\,R(e,f,j)$ by putting its arithmetic matrix
in prenex form and coding all existential number witnesses as Skolem
functions of earlier universal numbers, together with the original
real, in $f$. Use a total oracle decision procedure for $R$. A finite
string of length $l$ is rejected if some $j<l$ produces a false answer
within $l$ steps using only entries below $l$. Defer unanswered oracle
reads. Rejection persists under extension, the root is included and
bounded simulation is primitive recursive. An infinite branch is
exactly a witness $f$, since each failed test uses finite time and
finitely many entries. Thus well-foundedness of these trees is hard
under computable many-one maps.

At node $u$ enumerate **all** indices in order. For a nonchild continue
immediately. For a child request its loop result and then continue
on either answer. No loop has a normal return. On a well-founded
subtree induction gives grounded divergence, including at leaves which
keep searching for children. Conversely if a loop is grounded it
reaches every child test after finitely many parent steps. Each search
test terminates and every encountered query has an answer. An infinite
branch would give an infinite descending chain of calls. An outer
query on the root returning $I$ on either answer therefore gives the
many-one reduction to the finite-output domain. The equivalence for
this outer query alone is Lean theorem `finiteTest`. Finite branching of
the input tree must **not** be imposed.

### Operational implementation of the reduction

Here are details of why the loop argument survives compilation. They
are relevant since extensional equality of functions alone need not
preserve strict tests.

1. Use a fixed first-order register dispatcher with the index and
   node code as data. Zero and successor can be represented by the
   selectors $\lambda z\,s.z$ and $\lambda p\,z\,s.s\,p$. Supply both
   arms before inspecting a counter. Make both arms return a tail
   call, with the successor arm taking one more argument. The bounded
   simulation, pairing and search updates are ordinary total register
   routines. A transition either invokes the dispatcher with new data
   or has head $\Omega$ with exactly the suspended child and the two
   continuations. Recursion can use a self parameter $r$ with body
   calling $r\,r$ on new data, initially passing the dispatcher to
   itself. No recursion through a partially evaluated oracle is needed.
2. Compile the finite templates inside out by bracket abstraction.
   The following substitution invariant suffices. Applying $[x]M$ to
   $a$ gives $M[a/x]$ up to finitely many **suspended administrative**
   reductions. For a variable the wrapper is $I\,a$, for a constant
   subtree it is $K\,M\,a$, and the application rule first produces
   $([x]U\,a)([x]V\,a)$ by $S$. The two residual substitutions are
   smaller instances. Rename bound variables apart. This proof uses
   no reductions of $a$ or of the substituted program.
3. More explicitly, mark only those administrative contractions. A
   suspended term represents its expansion by a finite derivation
   generated by application congruence and the three wrappers above.
   To expose a demanded head, strip marked head wrappers, descending
   through function positions. Each such step consumes a derivation
   node, with the two smaller derivations already present for an $S$
   wrapper. An unmarked head has the same argument spine as its
   expansion up to suspended arguments. Selecting or copying arguments
   preserves finite derivations by discarding or copying their proofs.
   A new dispatcher or selector application introduces a fresh finite
   substitution derivation from step 2. Hence each machine transition
   consumes finitely many head steps and each dispatcher invocation
   consumes at least one. Selectors and dispatchers are always fully
   supplied on the active spine. Leftmost outermost reduction never
   enters a continuation before the head test. At an oracle head the
   child is itself a suspended call satisfying the same invariant.
   At the outer return the literal $I$ is exposed in finitely many
   steps. This argument uses no rewriting under a pending query.

This establishes the reduction at proof level. The Lean files do not
include a verified register-machine compiler or the subsequent
translation-cost and growth comparisons.

## Reproduction

From the repository root, using Lean 4.35.0, the pinned dependencies
of [lean/](../../lean/) and Python 3.10 or later, run

```sh
python paper5/audit/check.py
cd lean
lake build MetaGrowth.OmegaCalc
lake env lean ../paper5/audit/Amplification.lean
lake env lean ../paper5/audit/Xi.lean
```

The finite search enumerates all 17 expanded CNFs of at most five
genuine vertices and tests all 289 ordered pairs by direct injection
and meet checks. For graphs it constructs actual cores at depths 2,
3 and 4 whenever the genuine tree fits. It checks 144, 256 and 289
ordered pairs respectively, plus 45 exclusions of $K_4$. The solver
splits at degree-three vertices and searches for internally disjoint
simple paths of at least the original chain lengths, retaining loops
and parallel chains. This is exact for these connected cores since
each degree-two chain can be placed along such a path and every
subdivision supplies such paths. Cycle edges cannot use bridges.
No order, anchor or depth constraints are passed to the search.
Self-embeddings must succeed. As a negative control, replacing dummy
triangles by squares at depth one admits the forbidden $1\to0$
embedding. The search concerns the ordinal cores only. Finitary tests
are regression checks, independent of the general proofs above.
