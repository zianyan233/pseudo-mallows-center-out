import PMBasic

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

theorem mark_sum_one {α : Type} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ i, mark (i = a) * f i = f a := by
  classical
  simp [mark,ite_mul]

theorem mark_sum_one' {α : Type} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ i, mark (a = i) * f i = f a := by
  classical
  simp [mark,ite_mul]

/-- Single-cut increment: row rightward minus column arriving from the left. -/
theorem ht_step (r : Rank n) (i : Fin n) :
    ((ht r (i.val+1)).val : ℝ) - (ht r i.val).val =
      mark (i.val < (r i).val) - mark ((r.symm i).val < i.val) := by
  rw [ht_sum, ht_sum, ← sum_sub_distrib]
  conv_rhs =>
    lhs; rw [← mark_sum_one i (fun j => mark (i.val < (r j).val))]
  conv_rhs =>
    rhs; rw [← mark_sum_one (r.symm i) (fun j => mark (j.val < i.val))]
  rw [← sum_sub_distrib]
  refine Fintype.sum_congr _ _ (fun a => ?_)
  rw [r.eq_symm_apply, ← mark_and, ← mark_and]
  simp only [Fin.ext_iff,mark]
  split_ifs <;> first | omega | norm_num

theorem ht_area (r : Rank n) :
    cost r 1 = 2 * ∑ s ∈ range n, ((ht r (s+1)).val : ℝ) := by
  simp only [ht_sum]
  rw [sum_comm, mul_sum]
  have q : (∑ i : Fin n, (((r i).val : ℝ) - i.val)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp r (fun i => (i.val : ℝ)), sub_self]
  rw [← add_zero (cost r 1), ← q, cost, ← sum_add_distrib]
  refine Fintype.sum_congr _ _ fun i => ?_
  have f : (range n).filter (fun t => i.val < t+1 ∧ t+1 ≤ (r i).val) =
      Ico i.val (r i).val := by
    ext t
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [sum_mark, f, Nat.card_Ico]
  simp only [distF, Equiv.Perm.one_apply]
  by_cases e : i.val ≤ (r i).val
  · rw [Nat.cast_sub e, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast e))]
    ring
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero,
        abs_of_neg (sub_neg.mpr (by exact_mod_cast (lt_of_not_ge e)))]
    ring

def area (z : ℝ) (r : Rank n) (t m : ℕ) :=
  ∏ u ∈ range m, z^(ht r (t+u+1)).val

theorem wt_area (β : ℝ) (r : Rank n) : wt β r = area (Real.exp (-2*β)) r 0 n := by
  unfold wt area
  simp only [Nat.zero_add,← Real.exp_nat_mul, ← Real.exp_sum, ht_area,← sum_mul]
  congr 1; ring

end
end PM
