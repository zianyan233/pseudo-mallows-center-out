import PMProposal

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

theorem ratio (X : Score n) (o s : Rank n) :
    proposal X o s / P X s = Z X / seqZ X o s := by
  rw [proposal_eq, P]
  have a := Z_pos X
  have b := seqZ_pos X o s
  field_simp

/-- Exact joint objective; no surrogate marginal sum. -/
theorem elbo_identity (X : Score n) (o : Rank n) : ELBO X o = Real.log (Z X) - KL X o := by
  have h : KL X o = Real.log (Z X) - ELBO X o := by
    unfold KL ELBO
    simp only [ratio,Real.log_div (Z_pos X).ne' (seqZ_pos X o _).ne',mul_sub,
      sum_sub_distrib,← sum_mul,proposal_sum,one_mul]
  linarith

theorem KL_nonneg (X : Score n) (o : Rank n) : 0 ≤ KL X o := by
  have h : ∀ s, proposal X o s - P X s ≤
      proposal X o s * Real.log (proposal X o s / P X s) := by
    intro s
    have hp := P_pos X s
    have hq := proposal_pos X o s
    have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le
    rw [Real.log_div hq.ne' hp.ne']
    rw [Real.log_div hp.ne' hq.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hq.ne'] at ht
    linarith only [ht]
  simpa only [sum_sub_distrib,proposal_sum,P_sum,sub_self,KL] using
    (sum_le_sum (s := univ) (fun s _ => h s))

/-- Log 1+sum of all wrong posterior likelihood ratios. -/
theorem log_bound (X : Score n) {d : ℝ} (h : ∀ s ≠ 1, d ≤ L X s - L X 1) :
    Real.log (Z X) + L X 1 ≤ ((n.factorial - 1 : ℕ) : ℝ) * Real.exp (-d) := by
  have e : Real.log (Z X) + L X 1 = Real.log (Z X * Real.exp (L X 1)) := by
    rw [Real.log_mul (Z_pos X).ne' (Real.exp_pos _).ne',Real.log_exp]
  rw [e]
  apply le_trans (Real.log_le_sub_one_of_pos (mul_pos (Z_pos X) (Real.exp_pos _)))
  unfold Z
  rw [sum_mul,← add_sum_erase _ _ (mem_univ (1 : Rank n)),← Real.exp_add,
      neg_add_cancel,Real.exp_zero,add_comm,add_sub_cancel_right]
  apply le_trans (b := ∑ _ ∈ (univ : Finset (Rank n)).erase 1, Real.exp (-d))
  · refine sum_le_sum (fun s hs => ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [h s (mem_erase.mp hs).1]
  · simp [Rank,Fintype.card_perm,card_erase_of_mem]

theorem KL_bound (X : Score n) (o : Rank n) {B : ℝ}
    (h : ∀ s, L X s - L X 1 ≤ B) :
    KL X o ≤ Real.log (Z X) + L X 1 + (1-proposal X o 1)*B := by
  have k : ∀ s, proposal X o s * Real.log (proposal X o s / P X s) ≤
      proposal X o s * (Real.log (Z X) + L X 1) +
      (proposal X o s - mark (s=1)*proposal X o 1)*B := by
    intro s
    have p := proposal_pos X o s
    have r := mul_nonpos_of_nonneg_of_nonpos p.le (Real.log_nonpos p.le (proposal_le X o s))
    rw [Real.log_div p.ne' (P_pos X s).ne',P,Real.log_div (Real.exp_pos _).ne'
      (Z_pos X).ne',Real.log_exp]
    by_cases e : s = 1
    · rw [mark_yes e]
      subst s
      linarith only [r]
    · rw [mark_no e]
      linarith only [r,mul_le_mul_of_nonneg_left (h s) p.le]
  have q := sum_le_sum (s := univ) (fun s _ => k s)
  have f : (∑ i : Rank n, mark (i=1)) = 1 := by
    simpa using (mark_sum_one 1 (fun _ : Rank n => (1:ℝ)))
  simp only [sum_add_distrib,← sum_mul,sum_sub_distrib,proposal_sum,one_mul,f] at q
  exact q

end
end PM
