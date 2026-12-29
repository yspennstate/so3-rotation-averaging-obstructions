# Universal spectral obstructions and quadrupole variance barriers for rotation averaging operators on SO(3)

Zenodo: [doi:10.5281/zenodo.25627186](https://doi.org/10.5281/zenodo.25627186) (all versions).

Yitzchak Shmalo

The paper proves operator-norm lower bounds for symmetric averages of finitely many
rotations in SO(3), with no subgroup assumption, and compares them with the Kesten-McKay
radius sqrt(2k-1)/k. Every equal-angle tuple of at least 100 rotations fails the Ramanujan
bound, through a floor on the first three Weyl characters. For arbitrary angles, a spin-one
identity bounds the weighted axis concentration: coplanar axes fail from k = 18, and axes in
a polar cone of half-angle pi/6 from k = 6. At spins two and three, Legendre polynomials of
the displacement exclude equal-angle single-cone tuples from k = 14 and equal-angle coplanar
tuples from k = 8.

## Contents

- `paper/so3_quadrupole.tex`, [`paper/so3_quadrupole.pdf`](paper/so3_quadrupole.pdf) ([Zenodo version](https://doi.org/10.5281/zenodo.25627187)): the paper (15 pages).
- `paper/make_so3_figures.py`: draws the two figures into `paper/` (numpy, scipy, matplotlib).
- `lean/`: three Lean 4 modules (Lean 4.33.1 with Mathlib) proving the scalar inequalities
  used in Theorems 3.1-5.4, and `lean4331_replay.log`, the compiler output with
  `#print axioms` for each of the 40 theorems. The paper says which steps are formalized.
- `code/check_constants.py`: recomputes the constants and the integer cutoffs (sympy, numpy).
- `code/check_twelve_rotation_example.py`: exact spectra of the twelve-rotation example
  after Theorem 5.4 (sympy).
- `code/*_output.txt`: the output of the two checks.

## Reproducing

```
cd code
python check_constants.py
python check_twelve_rotation_example.py
cd ../paper
python make_so3_figures.py
pdflatex so3_quadrupole.tex && pdflatex so3_quadrupole.tex
```

To check a Lean module, compile it with `lean` inside a project that depends on Mathlib.
The replay log records the Lean version; the Mathlib commit was not recorded.
