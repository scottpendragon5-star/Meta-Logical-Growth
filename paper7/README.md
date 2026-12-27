# Paper VII verification

[Paper](paper7.pdf) · [LaTeX source](paper7.tex)

Use Lean 4.35.0 and its standard library. Run these commands from the
repository root to build [Fish7.lean](Fish7.lean) before checking
[Semantics.lean](Semantics.lean), which imports it.

```sh
mkdir -p lean/.lake/fish7
lean +leanprover/lean4:v4.35.0 -R paper7 -o lean/.lake/fish7/Fish7.olean paper7/Fish7.lean
LEAN_PATH=lean/.lake/fish7 lean +leanprover/lean4:v4.35.0 -R paper7 paper7/Semantics.lean
```

In PowerShell, use the following commands.

```powershell
New-Item -ItemType Directory -Force lean/.lake/fish7 | Out-Null
$env:LEAN_PATH = (Resolve-Path lean/.lake/fish7).Path
lean +leanprover/lean4:v4.35.0 -R paper7 -o lean/.lake/fish7/Fish7.olean paper7/Fish7.lean
lean +leanprover/lean4:v4.35.0 -R paper7 paper7/Semantics.lean
```

- `Fish7.finite_diagonal` proves the diagonal bound under pointwise inflation.
- `Fish7.Universe.distinction` separates the two constructions at input one.
- `Fish7.Universe.cubic_comparison` proves the cubic-budget comparison for
  structures satisfying the `Templates` hypothesis.

The paper supplies the numeral templates and the translation from the
duel syntax. The truth-class, reflection, expression-tree and fundamental
sequence arguments are also on paper.
