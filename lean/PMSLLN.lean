import PMConcentration

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology MeasureTheory
open scoped ENNReal
variable {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : α → ℝ} {X : ℕ → Ω → α}

theorem eventual_upper (h : FiniteIID μ p X) (h0 : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    {f : α → ℝ} (hf : ∀ a, |f a| ≤ 1) (hm : ∑ a, p a * f a = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, (∑ i ∈ range N, f (X i ω)) < ε * N := by
  obtain ⟨t,ht,he⟩ := subunit h0 h1 hf hm hε
  let g := fun a => t * (f a - ε)
  let b := ∑ a, p a * Real.exp (g a)
  have bp : 0 ≤ b := sum_nonneg fun _ _ => mul_nonneg (h0 _) (Real.exp_pos _).le
  have bl : b < 1 := he
  let E := fun N => {ω | 0 ≤ ∑ i ∈ range N, g (X i ω)}
  have sub : ∀ N, μ (E N) ≤ (ENNReal.ofReal b)^N := by
    intro N
    have a : μ.real (E N) ≤ b^N := cylinder_bound h h0 g N
    have c := ENNReal.ofReal_le_ofReal a
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_pow bp] at c
  have v : (∑' N, μ (E N)) ≠ ∞ :=
    ne_of_lt ((ENNReal.tsum_le_tsum sub).trans_lt
      (tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr bl)))
  filter_upwards [ae_eventually_notMem v] with ω hw
  filter_upwards [hw] with N hN
  change ¬ 0 ≤ ∑ i ∈ range N, t*(f (X i ω)-ε) at hN
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hN
  by_contra! bad
  exact hN (mul_nonneg ht.le (by linarith))

def indicatorDev (p : α → ℝ) (a x : α) : ℝ := mark (x=a)-p a

theorem indicator_law (h : FiniteIID μ p X) (h0 : ∀ a, 0 ≤ p a)
    (h1 : ∑ a, p a = 1) (a : α) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => (∑ i ∈ range N, mark (X i ω = a))/(N:ℝ))
      atTop (𝓝 (p a)) := by
  have ha : p a ≤ 1 := by
    rw [← h1]
    exact single_le_sum (fun j _ => h0 j) (mem_univ a)
  have hf : ∀ x, |indicatorDev p a x| ≤ 1 := by
    intro x
    unfold indicatorDev
    rw [abs_le]
    rcases mark_bit (x=a) with e|e <;> constructor <;> linarith [h0 a]
  have hm : (∑ x, p x * indicatorDev p a x) = 0 := by
    have z : ∑ x, p x * mark (x=a) = p a := by
      simpa only [mul_comm] using mark_sum_one a p
    simp only [indicatorDev,mul_sub,sum_sub_distrib,← sum_mul,z,h1,one_mul,sub_self]
  have gn : ∀ x, |(-indicatorDev p a x)| ≤ 1 := by simpa using hf
  have gm : (∑ x, p x * -indicatorDev p a x) = 0 := by
    simp only [mul_neg,sum_neg_distrib,hm,neg_zero]
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have both : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ N in atTop,
      |(∑ i ∈ range N, mark (X i ω=a))/(N:ℝ) - p a| < δ k := by
    apply ae_all_iff.mpr
    intro k
    have dp : 0 < δ k := by unfold δ; positivity
    filter_upwards [eventual_upper h h0 h1 hf hm dp,eventual_upper h h0 h1 gn gm dp]
      with ω u v
    filter_upwards [u,v,eventually_gt_atTop 0] with N hN gN npos
    simp only [indicatorDev,sum_neg_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hN gN
    rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,
       lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  filter_upwards [both] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with N hN
  rw [Real.dist_eq]
  exact lt_trans hN hk

variable {n : ℕ}

theorem typical_ae {β : ℝ} {ρ : Rank n} {R : ℕ → Ω → Rank n}
    (h : FiniteIID μ (Mallows β ρ) R) :
    ∀ᵐ ω ∂μ, TypicalAt β ρ (fun t => R t ω) := by
  apply ae_all_iff.mpr
  intro r
  exact indicator_law h (fun _ => (div_pos (Real.exp_pos _) (total_pos _ _)).le) (Mallows_sum _ _) r

end
end PM
