# Paper XI · Proof budgets for Bashicu seed segments

[PDF](paper11.pdf) · [LaTeX](paper11.tex) · [Lean template](PaperXI.lean.in) · [Build script](bridge.mjs)

This draft builds on the [Lean development by apgoucher and contributors](https://github.com/apgoucher/z2_eq_bm4/tree/9bd7bb00bf9f6f191be45704c38b9f019278765c).
The ordinal equality and fixed-height coverage are upstream results. Here we
change the budget calculation in the proof compiler and bound the seed
height covered by a given normalized Hilbert proof.

If the order defined by $\varphi$ covers the segment below the seed of
height $h$, every safe proof $D$ of its minimum principle satisfies

$$h\le M_D+2D_*+4\rho(\varphi)+69.$$

Here $M_D$ is the largest local charge, $D_*$ counts the most modus ponens
and generalization steps along one path, and $\rho$ is the upstream resource
rank. Section 4 specifies the safety restriction and prices. The exponential
example compares two compiler estimates for the same padded derivations.
The conclusion of those derivations has a fixed proof.

## Reproduce the Lean check

Use Git, Node.js and elan. Start at the root of `Meta-Logical-Growth` and
use a separate checkout for the dependency. Its own `lean-toolchain` selects
Lean 4.33.0-rc1. The main project's Lean 4.35.0 environment is independent.

```sh
git clone https://github.com/apgoucher/z2_eq_bm4.git ../z2_eq_bm4
cd ../z2_eq_bm4
git checkout --detach 9bd7bb00bf9f6f191be45704c38b9f019278765c
lake exe cache get Mathlib.Computability.RE Mathlib.Logic.Godel.GodelBetaFunction Mathlib.SetTheory.Ordinal.Family
lake build Z2BM4
cd ../Meta-Logical-Growth
node paper11/bridge.mjs ../z2_eq_bm4
```

The cache command accelerates the dependency build. On later runs only the
last command is needed if the dependency is already built at the pinned
revision. The script verifies the commit and checks for changes to tracked
files. It reads the pinned compiler and the context lemma for comprehension.
It renames the compiler definitions and replaces the two numerical bounds
for modus ponens and generalization, retaining the instruction bodies.
The generated file is written to `.lake/budget/PaperXI.lean` in the
dependency checkout and checked with `lake env lean -DwarningAsError=true`.
Upstream tracked sources remain unchanged.

## Scope

| Declarations in `PaperXI` | Result |
| --- | --- |
| `exact_accounting`, `Plan.bounds` | Old and revised producer budgets and their comparison |
| `pad_safe`, `exponential_gap` | A Hilbert family with exponential and linear estimates |
| `segment_le`, `budget_embedding`, `height_charge` | Order embeddings and height bounds for given producers |
| `Small.comp`, `realize` | Control of comprehension and existence of bounded leaf data |
| `safe_height`, `every_presentation`, `cofinal_cost` | Normalized proof bounds and coverage of every height |

The script prints axiom dependencies for these results. The check used
only `propext`, `Classical.choice` and `Quot.sound`.

The conversion to written proof lengths, the uniform arithmetic comparison,
the application to [Paper X](../paper10/README.md) and the Busy Beaver
bounds are mathematical arguments in Sections 4–6. The linear lower bound
on written length applies to the stated safe proof format with explicit
formulas, including DAGs. The size cost of normalizing unrestricted proofs
and a matching upper bound for canonical presentations remain open.
