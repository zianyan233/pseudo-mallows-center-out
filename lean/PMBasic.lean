import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


namespace PM
noncomputable section
open Finset
open scoped Classical

/-! Ranks are zero-based; β = α/n for n > 0. The item names are
their true ranks, so the true consensus is the identity permutation. -/
abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)
abbrev Level (n : ℕ) := Fin (n+1)
variable {n : ℕ}

def distF (i j : Fin n) : ℝ := |(i.val : ℝ) - j.val|
def cost (r s : Rank n) := ∑ i, distF (r i) (s i)
def wt (β : ℝ) (r : Rank n) := Real.exp (-β * cost r 1)
def gap (β : ℝ) (i j : Fin n) :=
  ∑ r : Rank n, wt β r * (distF (r i) j - distF (r i) i)

/-- A wrong rank that is no closer to the midpoint than the true rank. -/
def Outer (i j : Fin n) : Prop :=
  (j < i ∧ j.val + i.val + 1 ≤ n) ∨ (i < j ∧ n ≤ i.val + j.val + 1)

def ht (r : Rank n) (t : ℕ) : Level n :=
  ⟨(univ.filter (fun i : Fin n => i.val < t ∧ t ≤ (r i).val)).card,
   Nat.lt_succ_of_le (by
     simpa using card_filter_le (univ : Finset (Fin n)) (fun i => i.val < t ∧ t ≤ (r i).val))⟩

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_true : mark True = 1 := by simp [mark]
@[simp] theorem mark_false : mark False = 0 := by simp [mark]
theorem mark_yes {P : Prop} (h : P) : mark P = 1 := by simp [mark,h]
theorem mark_no {P : Prop} (h : ¬P) : mark P = 0 := by simp [mark,h]

theorem mark_and (P Q : Prop) : mark (P ∧ Q) = mark P * mark Q := by
  by_cases h : P <;> simp [mark,h]

theorem sum_mark {I : Type} (s : Finset I) (P : I → Prop) [DecidablePred P] :
    ∑ i ∈ s, mark (P i) = ((s.filter P).card : ℝ) := by
  classical
  rw [← Finset.sum_boole (R := ℝ) P s]
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : P i <;> simp [mark,h]

theorem ht_sum (r : Rank n) (t : ℕ) :
    ((ht r t).val : ℝ) = ∑ i : Fin n, mark (i.val < t ∧ t ≤ (r i).val) := by
  rw [sum_mark]
  rfl

@[simp] theorem ht_zero (r : Rank n) : ht r 0 = 0 := by
  ext
  simp [ht]

@[simp] theorem ht_end (r : Rank n) : ht r n = 0 := by
  ext
  simp [ht]

theorem ht_symm (r : Rank n) (t : ℕ) : ht r.symm t = ht r t := by
  apply Fin.ext
  suffices h : ((ht r.symm t).val : ℝ) = ((ht r t).val : ℝ) by exact_mod_cast h
  rw [ht_sum, ht_sum, ← Equiv.sum_comp r (fun i => mark (i.val < t ∧ t ≤ (r.symm i).val))]
  have e : (∑ i : Fin n, mark ((r i).val < t)) = ∑ i : Fin n, mark (i.val < t) :=
    Equiv.sum_comp r (fun i => mark (i.val < t))
  conv_lhs =>
    arg 2; ext i
    rw [r.symm_apply_apply]
  have L : (∑ i : Fin n, mark ((r i).val < t ∧ t ≤ i.val)) +
      (∑ i : Fin n, mark (i.val < t)) =
      (∑ i : Fin n, mark (i.val < t ∧ t ≤ (r i).val)) +
      (∑ i : Fin n, mark ((r i).val < t)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine Fintype.sum_congr _ _ (fun i => ?_)
    simp only [mark]
    split_ifs <;> first | omega | norm_num
  linarith

theorem wt_pos (β : ℝ) (r : Rank n) : 0 < wt β r := Real.exp_pos _

theorem wt_symm (β : ℝ) (r : Rank n) : wt β r.symm = wt β r := by
  unfold wt cost
  rw [← Equiv.sum_comp r (fun i => distF (r.symm i) ((1 : Rank n) i))]
  simp [distF, abs_sub_comm]

theorem distF_pos {i j : Fin n} (h : i ≠ j) : 0 < distF i j := by
  apply abs_pos.mpr
  apply sub_ne_zero.mpr
  exact_mod_cast (show i.val ≠ j.val by omega)

@[simp] theorem distF_self (i : Fin n) : distF i i = 0 := by simp [distF]
theorem distF_comm (i j : Fin n) : distF i j = distF j i := abs_sub_comm _ _

theorem cost_nonneg (r s : Rank n) : 0 ≤ cost r s :=
  sum_nonneg fun _ _ => abs_nonneg _

@[simp] theorem cost_self (r : Rank n) : cost r r = 0 := by simp [cost]

theorem cost_pos {r s : Rank n} (h : r ≠ s) : 0 < cost r s := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ s i := by
    by_contra! hs
    exact h (Equiv.ext hs)
  exact sum_pos' (fun i _ => abs_nonneg _) ⟨i, mem_univ _, distF_pos hi⟩

end
end PM
