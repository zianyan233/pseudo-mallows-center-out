import PMFinite

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}
def total (n : ℕ) (β : ℝ) := ∑ r : Rank n, wt β r
def population (n : ℕ) (β : ℝ) : Score n := fun i j =>
  β * ((∑ r, wt β r * distF (r i) j) / total n β)

theorem total_pos (n : ℕ) (β : ℝ) : 0 < total n β :=
  sum_pos (fun _ _ => wt_pos _ _) ⟨1,mem_univ _⟩

theorem population_row {β : ℝ} (hb : 0 < β) {i j : Fin n} (e : Outer i j) :
    0 < population n β i j - population n β i i := by
  unfold population
  rw [← mul_sub,div_sub_div_same,← sum_sub_distrib]
  simp only [← mul_sub]
  exact mul_pos hb (div_pos (gap_pos hb e) (total_pos _ _))

theorem total_center (β : ℝ) (s : Rank n) :
    (∑ r, Real.exp (-β * cost r s)) = total n β := by
  unfold total
  apply Fintype.sum_bijective _ (Equiv.mulRight s⁻¹).bijective
  intro r
  have e : (Equiv.mulRight s⁻¹) r = r * s⁻¹ := rfl
  rw [e,wt]
  congr 2
  unfold cost
  symm
  rw [← Equiv.sum_comp s (fun i => distF ((r*s⁻¹) i) ((1:Rank n) i))]
  simp

theorem population_strict {β : ℝ} (hb : 0 < β) {s : Rank n} (hs : s ≠ 1) :
    0 < ∑ r, wt β r * (cost r s - cost r 1) := by
  let x := fun r : Rank n => -β * (cost r s - cost r 1)
  have e : ∀ r, wt β r * Real.exp (x r) = Real.exp (-β * cost r s) := by
    intro r
    unfold wt x
    rw [← Real.exp_add]
    congr 1; ring
  have v : x 1 ≠ 0 := by
    unfold x
    rw [cost_self,sub_zero]
    exact mul_ne_zero (neg_ne_zero.mpr hb.ne') (cost_pos (Ne.symm hs)).ne'
  have h : (∑ r, wt β r * (x r+1)) < ∑ r, wt β r * Real.exp (x r) :=
    sum_lt_sum (fun r _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (wt_pos β r).le)
      ⟨1,mem_univ _,mul_lt_mul_of_pos_left (Real.add_one_lt_exp v) (wt_pos β _)⟩
  have k : (∑ r, wt β r * (x r+1)) =
      -β * (∑ r, wt β r * (cost r s - cost r 1)) + total n β := by
    unfold total x
    rw [mul_sum,← sum_add_distrib]
    refine Fintype.sum_congr _ _ (fun r => ?_)
    ring
  rw [k] at h
  simp only [e,total_center] at h
  by_contra! bad
  linarith only [h,mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb.le) bad]

theorem aggregate (β : ℝ) (s : Rank n) :
    L (population n β) s = β * ((∑ r, wt β r * cost r s) / total n β) := by
  simp only [L,population,div_eq_mul_inv,← mul_sum,← sum_mul]
  rw [sum_comm]
  simp only [cost,mul_sum]

theorem population_global {β : ℝ} (hb : 0 < β) {s : Rank n} (hs : s ≠ 1) :
    0 < L (population n β) s - L (population n β) 1 := by
  rw [aggregate, aggregate,← mul_sub,div_sub_div_same,← sum_sub_distrib]
  simp only [← mul_sub]
  exact mul_pos hb (div_pos (population_strict hb hs) (total_pos _ _))

theorem positive_min {α : Type} [Finite α] (f : α → ℝ) (good : ∀ a, 0 < f a) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, c < f a := by
  rcases isEmpty_or_nonempty α with e|e
  · exact ⟨1,one_pos,fun a => isEmptyElim a⟩
  obtain ⟨a,ha⟩ := Finite.exists_min f
  exact ⟨f a/2,half_pos (good a),fun b => (half_lt_self (good a)).trans_le (ha b)⟩

theorem margins (n : ℕ) {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧
      (∀ i j, Outer i j → c < population n β i j - population n β i i) ∧
      (∀ s ≠ 1, c < L (population n β) s - L (population n β) 1) := by
  obtain ⟨a,ha,va⟩ := positive_min
    (fun p : {p : Fin n × Fin n // Outer p.1 p.2} =>
      population n β p.val.1 p.val.2 - population n β p.val.1 p.val.1)
    (fun p => population_row hb p.property)
  obtain ⟨b,hb',vb⟩ := positive_min
    (fun s : {s : Rank n // s ≠ 1} => L (population n β) s.val - L (population n β) 1)
    (fun s => population_global hb s.property)
  exact ⟨min a b, lt_min ha hb', fun i j h => lt_of_le_of_lt (min_le_left _ _) (va ⟨(i,j),h⟩),
    fun s h => lt_of_le_of_lt (min_le_right _ _) (vb ⟨s,h⟩)⟩

end
end PM
