# Paper VIII · BIG FOOT and rank-bounded naming

[Paper](paper8.pdf) · [LaTeX](paper8.tex) · [Lean](PaperVIII.lean) · [Formula generator](witness.mjs)

The historical starting point is [Fish, Sections 8.7–8.8](https://gyafun.jp/ln/largenumber.pdf#page=255).
The original FOOT page and the full specifications of the other two
entries were unavailable. The results below concern explicit readings
of the reported rules.

| Rule | Result |
| --- | --- |
| Allow the final bracket in the tests for its own first value | No strict bound can satisfy the tests. |
| Allow earlier constants and all parameters of lower rank | The bracket enumerates the ordinals $d$ with $V_d \prec V$, assuming ordinary truth with class replacement. |
| Use quantifier depth in a fixed finite relational language | Only finitely many objects can be named at each depth. This applies to the reported graph form of Sasquatch once its relation is fixed. |
| Specify the depth but leave the truth predicate open | Two stratified choices give opposite comparisons with the reconstructed BIG FOOT. |

## What the comparison means

Write $F$ for the maximum in the bracket language, $B=10^{100}$,
$q=12\uparrow\uparrow12$, and $D_P$ for the maximum at a quantifier
depth with extra binary predicate $P$. In the shared spelling of Papers
VII and VIII, for either the bracket graph or ordinary truth as $P$,

$$
\mathrm{Fish}_7 < F(B) < D_P(q) < F^2(B)
\le F^{10}(B) < D_{T^+}(q).
$$

The second row of $T^+$ provides truth for formulas using the bracket.
Theorem 5.1 gives the full argument. Identifying either version with
Little Bigeddon would require its exact truth and rank clauses.
Identifying the graph with Sasquatch would require the definition of
its underlying function. No comparison here is invariant under arbitrary
changes to the symbol costs.

## Checks

From this directory, with Node.js and no npm packages, run

```sh
node witness.mjs
```

The generator expands abbreviations, prints each tree into memory, and
parses it again. It checks scopes, length, rank and the auxiliary relation
slot. The first formula has 1,277,906 symbols, rank 37 and one bracket
atom. To inspect this exact prefix string, run `node witness.mjs --emit`.
The statistics go to standard error. The tag letters are `=`, `M`, `J`,
`!`, `&` and `E`. The meaning of the third tag depends on the target
language. Each variable is a run of ones followed by a zero.

The generator checks syntax. Sections 3, 5 and 6 justify semantics by
induction on the defining tables. The program never evaluates a truth
predicate for the universe.

With the repository's Lean 4.35.0 and matching mathlib dependencies built,
run from the repository root

```sh
cd lean
lake env lean -DwarningAsError=true ../paper8/PaperVIII.lean
```

| Lean declaration | Coverage |
| --- | --- |
| `self_obstruction`, `reflected_unique`, `stage` | Abstract boundary arguments, with the substitution hypothesis explicit |
| `invariant`, `profile_count`, `name_bound` | Preservation under equal profiles and the bound on the number of named objects |
| `characteristic`, `names_iff` | Existence of characteristic formulas and the singleton criterion |
| `unbounded_values` | Constant function graphs preclude a uniform numerical bound |

The Lean domain is a type. Class reflection, correctness of the generated
templates and numerical comparisons are proved on paper. To rebuild the
PDF, run `pdflatex paper8.tex` twice inside this directory.
