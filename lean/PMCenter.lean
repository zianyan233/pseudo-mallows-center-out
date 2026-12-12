import PMKernel

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

/-- Disintegration of the unnormalized rank measure at one adjacent pair of cuts. -/
theorem edge_identity (β : ℝ) (i : Fin n) (g : Level n → Level n → ℝ) :
    ∑ r : Rank n, wt β r * g (ht r i.val) (ht r (i.val+1)) =
    ∑ h, ∑ j, walk n (Real.exp (-2*β)) i.val h * T h j * g h j *
        walk n (Real.exp (-2*β)) (n-1-i.val) j := by
  let z := Real.exp (-2*β)
  let W := fun r : Rank n => area z r 0 i.val
  have hp : i.val+1+(n-1-i.val)=n := by omega
  have s := suffix (Real.exp_pos (-2*β)) hp ((area_early z i.val).upd' z g)
      (Mass.upd' (i := i) (area_early z i.val) (area_mass z (Nat.le_of_lt i.isLt)) z g)
  have e : (∑ r : Rank n, wt β r * g (ht r i.val) (ht r (i.val+1))) =
      ∑ r, upd z i.val W g r * area z r (i.val+1) (n-1-i.val) := by
    refine Fintype.sum_congr _ _ fun r => ?_
    have t : area z r 0 n = area z r 0 (i.val+1) * area z r (i.val+1) (n-1-i.val) := by
      unfold area
      simpa only [Nat.zero_add,hp] using
        (prod_range_add (fun k => z^(ht r (k+1)).val) (i.val+1) (n-1-i.val))
    rw [wt_area,t,area_upd]
    unfold upd W
    ring
  rw [e,s]
  simp only [move, sum_mul, div_eq_mul_inv]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun h => Fintype.sum_congr _ _ fun j => ?_
  dsimp [z]
  field_simp

theorem drift {β : ℝ} {i : Fin n} (hi : i.val ≤ n-1-i.val) :
    0 ≤ ∑ r : Rank n, wt β r * (((ht r (i.val+1)).val : ℝ) - (ht r i.val).val) := by
  rw [edge_identity β i (fun h j => (j.val:ℝ)-h.val)]
  apply pair_nonneg
  intro h j
  rw [T_symm j h]
  rcases le_total h j with e | e
  · have ev : (h.val:ℝ) ≤ j.val := by exact_mod_cast (show h.val ≤ j.val from e)
    have k := mul_nonneg (mul_nonneg (T_nonneg h j) (sub_nonneg.mpr ev))
        (sub_nonneg.mpr (walk_minor (Real.exp_pos (-2*β)) hi e))
    linarith only [k]
  · have ev : (j.val:ℝ) ≤ h.val := by exact_mod_cast (show j.val ≤ h.val from e)
    have k := mul_nonneg (mul_nonneg (T_nonneg h j) (sub_nonneg.mpr ev))
        (sub_nonneg.mpr (walk_minor (Real.exp_pos (-2*β)) hi e))
    linarith only [k]

theorem tail_balance (β : ℝ) {i : Fin n} (hi : i.val ≤ n-1-i.val) :
    0 ≤ ∑ r : Rank n, wt β r * (mark (i.val < (r i).val) - mark ((r i).val < i.val)) := by
  have e : (∑ r : Rank n, wt β r * mark ((r.symm i).val < i.val)) =
      ∑ r : Rank n, wt β r * mark ((r i).val < i.val) := by
    have h : Function.Involutive (fun r : Rank n => r.symm) := fun _ => rfl
    apply Fintype.sum_bijective _ h.bijective
    intro r
    rw [wt_symm]
  have k := drift (β := β) hi
  simp only [ht_step,mul_sub,sum_sub_distrib,e] at k ⊢
  exact k

theorem left_outward (β : ℝ) {i j : Fin n} (hi : i ≤ i.rev) (hj : j < i) :
    0 < gap β i j := by
  have a : i.val ≤ n-1-i.val := by
    change i.val ≤ i.rev.val at hi
    rw [Fin.val_rev] at hi; omega
  let sign := fun r : Rank n => mark (i.val < (r i).val) - mark ((r i).val < i.val)
  have hd := distF_pos (Ne.symm (ne_of_lt hj))
  have b : 0 ≤ ∑ r : Rank n, wt β r * sign r * distF i j := by
    rw [← sum_mul]
    exact mul_nonneg (tail_balance β a) hd.le
  refine lt_of_le_of_lt b (sum_lt_sum (fun r _ => ?_) ⟨1,mem_univ _,?_⟩)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (wt_pos β r).le
    have e : (j.val:ℝ) < i.val := by exact_mod_cast (show j.val < i.val from hj)
    rcases lt_trichotomy (r i).val i.val with hl|he|hg
    · simp only [sign,mark_yes hl,mark_no (not_lt.mpr hl.le)]
      unfold distF
      linarith [abs_sub_le ((r i).val:ℝ) j.val i.val, abs_sub_comm (j.val:ℝ) i.val]
    · simp only [sign,he,lt_self_iff_false,mark_false,sub_self,zero_mul,distF]
      simp
    · have ge : (i.val:ℝ) < (r i).val := by exact_mod_cast hg
      simp only [sign,mark_yes hg,mark_no (not_lt.mpr hg.le),distF,
        abs_of_pos (sub_pos.mpr ge),abs_of_pos (sub_pos.mpr e),
        abs_of_pos (sub_pos.mpr (e.trans ge))]
      linarith
  · simpa [sign] using mul_pos (wt_pos β (1 : Rank n)) hd

end
end PM
