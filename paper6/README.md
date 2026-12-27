# Paper VI verification

[Paper](paper6.pdf) · [LaTeX source](paper6.tex)

Run these commands from this directory with Lean 4.35.0 and Python 3.10 or later.
Both checks use only the standard libraries.

```sh
lean +leanprover/lean4:v4.35.0 PaperVI.lean
python check_loader.py
```

[PaperVI.lean](PaperVI.lean) checks the abstract cost inequalities, the
accumulator bound, the finite recurrence and the initial height given the
trace length and record bounds. [check_loader.py](check_loader.py) compares
the recurrence with a separate parser for inputs 0 through 99. For the first
call on 99 it checks 30,418 returns and a tower height of 30,422 with base 1.

The paper gives the arguments for the machine simulations, type theory and
the correspondence between the model and Loader's source.
