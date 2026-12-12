import PMAsymptotic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology MeasureTheory
open scoped ENNReal
variable {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]

/-- IID on a finite alphabet, spelled out as the law of every finite prefix.
We require measurability of the coordinate events explicitly. -/
structure FiniteIID (μ : Measure Ω) (p : α → ℝ) (X : ℕ → Ω → α) : Prop where
  measurable : ∀ i a, MeasurableSet {ω | X i ω = a}
  cylinder : ∀ (N : ℕ) (s : Fin N → α),
    μ.real {ω | ∀ i : Fin N, X i.val ω = s i} = ∏ i, p (s i)

theorem exp_quadratic {x : ℝ} (hx : x ≤ 1/2) : Real.exp x ≤ 1 + x + 2*x^2 := by
  have y := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at y
  have u : (1-x) * Real.exp x ≤ 1 := by
    rw [show 1-x = -x+1 by ring]
    rw [← one_div] at y
    exact (le_div_iff₀ (Real.exp_pos _)).mp y
  have v : 0 ≤ x^2*(1-2*x) := mul_nonneg (sq_nonneg _) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
  linarith only [u,v]

/-- A strictly subunit exponential moment of f-ε, for centered |f|≤1. -/
theorem subunit {p f : α → ℝ} (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hf : ∀ a, |f a| ≤ 1) (hm : ∑ a, p a * f a = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∑ a, p a * Real.exp (t * (f a - ε)) < 1 := by
  let t : ℝ := min (1/4) (ε/4)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hu : t ≤ 1/4 := min_le_left _ _
  have hv : t ≤ ε/4 := min_le_right _ _
  have h : ∀ a, p a * Real.exp (t * f a) ≤ p a * (1+2*t^2) + p a * f a * t := by
    intro a
    obtain ⟨hl,hr⟩ := abs_le.mp (hf a)
    have l : -t ≤ t*f a := by linarith only [mul_le_mul_of_nonneg_left hl ht.le]
    have r : t*f a ≤ t := by linarith only [mul_le_mul_of_nonneg_left hr ht.le]
    have q := exp_quadratic (show t*f a ≤ 1/2 by linarith)
    have w := mul_nonneg (sub_nonneg.mpr r) (show 0 ≤ t+t*f a by linarith)
    have v : Real.exp (t*f a) ≤ 1+2*t^2+f a*t := by linarith only [q,w]
    linarith only [mul_le_mul_of_nonneg_left v (h0 a)]
  have k := sum_le_sum (s := univ) (fun a _ => h a)
  rw [sum_add_distrib,← sum_mul,← sum_mul,h1,hm,one_mul,zero_mul,add_zero] at k
  refine ⟨t,ht,?_⟩
  have g : 1 + 2*t^2 < Real.exp (t*ε) := by
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [mul_pos ht (show 0 < ε-2*t by linarith)]
  simp only [mul_sub t,Real.exp_sub,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [← div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  exact k.trans_lt g

theorem cylinder_bound {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : α → ℝ} {X : ℕ → Ω → α} (h : FiniteIID μ p X)
    (h0 : ∀ a, 0 ≤ p a) (g : α → ℝ) (N : ℕ) :
    μ.real {ω | 0 ≤ ∑ i ∈ range N, g (X i ω)} ≤ (∑ a, p a * Real.exp (g a))^N := by
  let C := fun s : Fin N → α => {ω | ∀ i : Fin N, X i.val ω = s i}
  let U := (univ : Finset (Fin N → α)).filter (fun s => 0 ≤ ∑ i, g (s i))
  have sub : {ω | 0 ≤ ∑ i ∈ range N, g (X i ω)} ⊆ ⋃ s ∈ U, C s := by
    intro ω hω
    refine Set.mem_iUnion.mpr ⟨fun i => X i.val ω,Set.mem_iUnion.mpr ⟨?_, fun i => rfl⟩⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [Fin.sum_univ_eq_sum_range (fun i => g (X i ω)) N]
    exact hω
  have v := (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le U C)
  apply le_trans v
  have e (s : Fin N → α) : 0 ≤ ∏ i, p (s i) * Real.exp (g (s i)) :=
    prod_nonneg (fun _ _ => mul_nonneg (h0 _) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ s ∈ U, ∏ i, p (s i) * Real.exp (g (s i)) := by
      refine sum_le_sum (fun s hs => ?_)
      have q := (mem_filter.mp hs).2
      unfold C
      rw [h.cylinder,prod_mul_distrib,← Real.exp_sum]
      exact le_mul_of_one_le_right (prod_nonneg (fun _ _ => h0 _)) (Real.one_le_exp_iff.mpr q)
    _ ≤ ∑ s : Fin N → α, ∏ i, p (s i) * Real.exp (g (s i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => e s)
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) (a : α) => p a * Real.exp (g a))]
      simp

end
end PM
