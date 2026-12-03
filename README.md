# The Asymptotic Proof of the Weak Total Coloring Conjecture

Zhijun Lu, Chengshuo Qiao, Qirui Ying

- [Paper (PDF)](paper.pdf)
- [Lean project and proof map](lean/README.md)
- [Theorem 1.8 and the common-threshold result](lean/mathlib/WeakTotalColoringMathlib/Theorem18Proof.lean)
- [Theorem 1.9](lean/mathlib/WeakTotalColoringMathlib/Theorem19Proof.lean)

Theorem 1.8 gives a total coloring with at most Δ + 3 colors for finite simple graphs of sufficiently large maximum degree Δ. Theorem 1.9 gives Δ + 2 under an additional bound on the maximum codegree. Both statements retain the large-degree threshold.

## Lean verification

The repository contains the Lean sources and Lake manifests from the accompanying archive. The proof package selects Lean 4.33.1. The Mathlib subproject pins Mathlib and the upstream Vizing edge-coloring formalization.

Build and inspect the main declarations from the repository root.

~~~sh
cd lean/mathlib
lake build
lake env lean CheckWeakTotalColoringMathlib.lean
~~~

The supplied project notes record the three standard axioms for the main results. The published source also includes the audit commands for checking these dependencies. To check the core package, run the following commands from the repository root.

~~~sh
cd lean
lake build
lake env lean CheckWeakTotalColoring.lean
~~~
