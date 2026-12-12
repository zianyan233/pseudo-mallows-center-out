import PMSLLN

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology MeasureTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A uniform-in-orders exponential rate for equation (7), with one
deterministic constant depending only on fixed n and α. -/
theorem iid_rate (hn : 0 < n) {α : ℝ} (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Rank n) (R : ℕ → Ω → Rank n),
    FiniteIID μ (Mallows (α/n) ρ) R →
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ∀ o, VAt ρ o →
      KL (scores (α/n) (fun t => R t ω) N) o ≤ errorBound n (c*N) (scale n (α/n)*N) := by
  obtain ⟨c,hc,h⟩ := rate n (show 0 < α/n by positivity)
  refine ⟨c,hc,fun ρ R e => ?_⟩
  exact (typical_ae e).mono (fun _ hω => h _ _ hω)

/-- Simultaneous vanishing joint KL and absolute regret, for all choices
of center-out order, in the stated iid model. -/
theorem iid_optimal (hn : 0 < n) {α : ℝ} (ha : 0 < α) {ρ : Rank n} {R : ℕ → Ω → Rank n}
    (h : FiniteIID μ (Mallows (α/n) ρ) R) :
    ∀ᵐ ω ∂μ, ∀ o, VAt ρ o →
      Tendsto (fun N => KL (scores (α/n) (fun t => R t ω) N) o) atTop (𝓝 0) ∧
      Tendsto (fun N => regret (scores (α/n) (fun t => R t ω) N) o) atTop (𝓝 0) := by
  filter_upwards [typical_ae h] with ω e
  exact fun _ ho => optimal (by positivity) e ho

/-- The uncentered limit appearing literally in the conjecture is
negative infinity for every order when n≥2. -/
theorem iid_raw_limit (hn : 2 ≤ n) {α : ℝ} (ha : 0 < α) {ρ : Rank n} {R : ℕ → Ω → Rank n}
    (h : FiniteIID μ (Mallows (α/n) ρ) R) :
    ∀ᵐ ω ∂μ, ∀ o, Tendsto (fun N => ELBO (scores (α/n) (fun t => R t ω) N) o)
      atTop atBot := by
  have hn' : 0 < n := by omega
  filter_upwards [typical_ae h] with ω e
  exact fun o => raw_limit hn (by positivity) e o

end
end PM
