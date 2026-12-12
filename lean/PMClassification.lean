import PMConverse
import PMSmall

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology MeasureTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- For sufficiently weak positive Mallows tilt, every order outside
the V set fails. Thus this is the exact class that works at every scale;
the stated small-scale sufficient bound need not be sharp. -/
theorem iid_classification (hn : 0 < n) {α : ℝ} (ha : 0 < α) (small : α*(n:ℝ)^2 < 1)
    {ρ : Rank n} {R : ℕ → Ω → Rank n} (h : FiniteIID μ (Mallows (α/n) ρ) R) :
    ∀ᵐ ω ∂μ, ∀ o,
      (VAt ρ o ↔ Tendsto (fun N => KL (scores (α/n) (fun t => R t ω) N) o) atTop (𝓝 0)) ∧
      (VAt ρ o ↔ Tendsto (fun N => regret (scores (α/n) (fun t => R t ω) N) o) atTop (𝓝 0)) ∧
      (¬VAt ρ o → Tendsto (fun N => KL (scores (α/n) (fun t => R t ω) N) o) atTop atTop ∧
        Tendsto (fun N => regret (scores (α/n) (fun t => R t ω) N) o) atTop atTop) :=
  classify (by positivity) (fun _ ho => weak_inversion_explicit ha small ho) h

end
end PM
