# Paper X · Recursive compression of numerical descriptions

[PDF](paper10.pdf) · [LaTeX](paper10.tex) · [Lean](PaperX.lean) · [Generator](levels.mjs) · [Tests](check.mjs)

Level zero uses the decimal literal matrix words of [Paper IX](../paper9/README.md).
A further suffix `[x]` applies the two-column seed at the height given by the
preceding expression, with positive height and literal decimal counter `x`.
Thus `[99][9][9]` first evaluates the seed at height 99 and then uses its
output as a new height. Depth counts the extra suffixes. The union permits
arbitrary finite nesting.

## Examples

Run from the repository root with Node.js. The arguments are the character
budget, the source depth (a nonnegative integer or `all`) and the finite
target depth. The last two default to `all` and `0`.

```sh
node paper10/levels.mjs 14 1 0
node paper10/levels.mjs 20 all 1
node paper10/check.mjs
```

| Source word maximizing the output | Minimum target length |
| --- | --- |
| `[999999999][9]` | `4000000001` at level zero |
| `[999][9][9][9][9][9]` | `4 * value([999][9][9][9]) + 8` at level one |

The generator prints the short word and a symbolic cost. It only evaluates
the inner expression numerically when it is a blank matrix with a counter.
For downward translations the maximizing output also realizes the worst
minimum target length. Upward translations cost the original budget in
the worst case, as witnessed by even numbers.

## Verification

```sh
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true paper10/PaperX.lean
```

The file uses only `Std`. Its abstract `Frame` assumes literal records,
a literal decoding bound and a tight minimum-cost suffix. The decoding cost
must grow by at least one per unit of input and cover the suffix overhead
above the minimum literal budget.

| Declarations in `PaperX.Frame` | Result |
| --- | --- |
| `records`, `recurrence` | Attainment and growth of the maxima |
| `flatten`, `keep`, `optimal` | A uniform allowance for shorter words and a matching lower bound |
| `exact_cost`, `envelope_shift` | Exact downward cost and matching maxima at finite depth |
| `stabilize_at`, `short_cost`, `unlimited_exact` | Depth cutoff and translation from the union |
| `separation`, `protected_cost` | Affine separation at nonempty target budgets and upward cost under additional hypotheses |

The BM4 instance, the first missing value and the several-argument tree
theorem are proved on paper. The tree theorem charges each occurrence of a
subtree. It does not cover sharing.

The tests check selected BM4 words and lengths and the depth cutoff through
128 characters. Two independent minimum-cost calculations check the abstract
formulas on small systems. One enumerates 90 cases of the affine example of
Section 2. The other enumerates 78 cases of the Section 5 tree example with
all-ones literals. They do not evaluate large BM4 outputs.

[Paper XI](../paper11/README.md) uses the resulting heights in comparisons
for second-order arithmetic.
