# Center-out orders for footrule Pseudo-Mallows

[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25129001.svg)](https://doi.org/10.5281/zenodo.25129001)

[Six-page note (PDF)](paper/center-out.pdf) · [TeX](paper/center-out.tex) · [Proof in Markdown](PROOF.md)

This project addresses the Optimal Pseudo-Mallows Conjecture in [Liu et al., ICML 2026, §2.2](https://proceedings.mlr.press/v306/liu26ee.html). Fix the number of items, use the footrule Mallows law with iid full rankings, a uniform prior and a single fixed visit order. The divergence is the **joint** reverse KL of (7), not the marginal approximation used in Appendix B.2.

* **Every fixed α > 0.** Every center-out order, with either tie choice at each layer, has exponentially vanishing KL and vanishing absolute ELBO regret almost surely.
* **If 0 < α n² < 1.** These are exactly the orders with either property. For every noncenter-out order, both KL and regret tend to +∞ almost surely. This is a sufficient weak-signal range, not a sharp cutoff.
* **Literal uncentered objective.** For n ≥ 2 the unnormalized ELBO in (8) tends to −∞ for every order. Its extended-real limit alone cannot distinguish orders. The meaningful regret comparison uses the original finite-N objective.

The results do not claim exact finite-N maximization or uniqueness at every fixed scale. They do not address partially observed rankings, varying item counts or randomized order mixtures.

## Checked statements

- [All-scale theorem](lean/PMConclusion.lean), [weak-signal classification](lean/PMClassification.lean)
- [Probability model](lean/PMConcentration.lean), [indicator strong law](lean/PMSLLN.lean)
- [Fresh build log](lean-build.log), [independent replay](verification/independent-build.log), [all public theorem probes](verification/all-axioms.log)

Lean uses zero-based ranks. In Definition 2.1, order o visits items and the priority permutation v is its inverse. The predicate `VAt ρ o` is nondecreasing |2ρ(o(k))+1−n|. A tied pair may be visited in either order. `FiniteIID` requires measurable coordinate events and the exact joint mass of every finite prefix. It does not assume convergence of empirical frequencies. The proofs use no test outputs.

## Replay

Python uses the standard library. Lean 4.33.1 and Mathlib v4.33.1 are pinned. From a clean checkout with elan and Python 3:

```sh
python3 verify.py
python3 weak_signal.py
python3 finite.py
cd lean
lake exe cache get Mathlib.Data.Fintype.Perm Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.MeasureTheory.Measure.Real Mathlib.MeasureTheory.Measure.Typeclasses.Probability Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
lake build PseudoMallows
lake env lean ../verification/DeepProbe.lean
```

The cache command is optional when dependencies are already compiled. The [finite checks](verification/exact.log) use integers or fractions. `finite.py` is an optional **Python-only** example distinguishing exact finite-sample optimality from the limit theorem. It is not an additional Lean claim. The path multiplicities used in the proof are classical; see [Guay-Paquet and Petersen (2014)](https://doi.org/10.37236/4329).

This is an AI-assisted research note. The replay checks formal statements and proofs, not publication priority or external peer review.
