# Paper IX · Description efficiency of Bashicu matrices

[PDF](paper9.pdf) · [LaTeX](paper9.tex) · [Lean](PaperIX.lean) · [Generator](winner.mjs) · [Tests](check.mjs)

This draft uses [Hunter's standard BM4 expansion and generated domain](https://arxiv.org/abs/2307.04606v3).
It increments the counter **before** expanding, as in
[the calculator's option 2](https://kyodaisuu.github.io/basmat/definition.html).
The answer is the counter at the empty matrix. Every character of the
initial matrix, punctuation and counter counts. The decimal and binary
alphabets and the repeated-row abbreviation are specified in Sections
4 and 5. Binary-entry costs are symbol counts in a finite alphabet.

## A maximizer at any budget

From this directory, run Node.js without additional packages.

```sh
node winner.mjs 20
node winner.mjs 20 10 macro
node winner.mjs 8 2 literal
```

The arguments are the number of characters, the base (10 or 2), and the
mode (`literal` or `macro`). The generator prints the winning description
and the minimum length of any literal description of its value.
It materializes the short word and does not run the matrix to completion.

| Budget | System | Maximizer | Minimum literal length |
| ---: | --- | --- | ---: |
| 11 | Decimal | `[999999999]` | 11 |
| 12 | Decimal | `(0)(1)(2)[9]` | 12 |
| 13 | Decimal | `(0,0)(1,1)[9]` | 13 |
| 20 | Decimal | `(0,0,0)(1,1,1)[9999]` | 20 |
| 20 | Decimal with abbreviation | `99999999999999999[9]` | 400,000,000,000,000,001 |
| 8 | Binary entries | `#00#11@1` | 8 |
| 8 | Binary entries with abbreviation | `111111@1` | 130 |

For budgets of at least 13 decimal characters or 8 binary-entry symbols,
the literal winner has two columns. Use the greatest affordable number
of rows with one digit reserved, then maximize the argument with every
remaining digit. The abbreviation writes the row count as an integer.
For budget $N\ge4$, removing it costs exactly $4\cdot10^{N-3}+1$
decimal characters or $2^{N-1}+2$ binary-entry symbols in the worst case.
The lower bounds allow changing the whole matrix and argument.

## Verification

```sh
node check.mjs
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true PaperIX.lean
```

The JavaScript tests compare two implementations of one expansion,
using parent chains and ancestor sets. They check 17,155 transitions
from 3,431 matrices, prefix inequalities, small traces, the arithmetic of
budget shapes through 128 characters, and generator lengths. The finite
tests do not prove termination or estimate an ordinal.

The Lean file uses only Std. `Passage` records counter changes between
successive prefix visits, and `derive_seed` turns hypotheses about these
visits into inequalities. `Candidate` specifies three possibilities for
a literal competitor. `envelope` proves the binary optimization for this
model. `previous`, `unpack`, `peak_size` and `macro_lower` cover the
key numerical estimates for the binary abbreviation.

The BM4 interpretation of the hypotheses, the full decimal proof,
the comparison of the two spellings and the machine bounds are arguments
in the paper. The scope excludes arbitrary nongenerated arrays, Hardy
mode and free or recursively specified initial counters.
