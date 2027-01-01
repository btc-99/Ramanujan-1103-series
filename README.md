# An elementary derivation of Ramanujan’s 1103 series for 1/π

Taylor Cat Alice

[Read the paper (PDF)](paper.pdf) · [LaTeX source](build/main.tex) · [Lean formalization](lean/)

The paper derives the 1103 series using real elliptic integrals and a symmetric modular equation of degree 29.

| Manuscript | Lean declaration |
| --- | --- |
| Theorem A, the series for 1/π | [ramanujan_1103](lean/Ramanujan1103/TheoremA.lean), with the summand and sum in [Target](lean/Ramanujan1103/Series.lean) |
| Theorem B, the degree-29 equivalence for 0 < ℓ < k < 1 | [modular_29](lean/Ramanujan1103/TheoremB.lean), with the integral and variables in [Moduli.lean](lean/Ramanujan1103/Moduli.lean) |

The manuscript derives a parameterized series identity. The Lean proof assembles that identity at the center used in Theorem A.

## Verify the proofs

Install Git and [Lean via elan](https://lean-lang.org/install/). From the repository root run the following commands. The toolchain file selects Lean 4.24.0 and the Lake manifest pins the mathlib revision.

    cd lean
    lake exe cache get
    lake build
    lake env lean Ramanujan1103.lean

The last command prints the axiom dependencies of 19 declarations, including both main theorems. The expected list for each is propext, Classical.choice, and Quot.sound.

## Build the manuscript

With pdfLaTeX installed, start in the repository root.

    cd build
    pdflatex -halt-on-error main.tex
    pdflatex -halt-on-error main.tex

The output is build/main.pdf. The bibliography is included in the source.
