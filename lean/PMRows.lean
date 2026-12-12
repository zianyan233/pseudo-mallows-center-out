import PMCenter
import PMMonge

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}
@[simp] theorem gap_self (β : ℝ) (i : Fin n) : gap β i i = 0 := by simp [gap]

def excess (i j a b : Fin n) (r : Rank n) :=
  (distF (r i) b - distF (r i) a) - (distF (r j) b - distF (r j) a)

theorem excess_identity (β : ℝ) (i j a b : Fin n) :
    2 * ((gap β i b - gap β i a) - (gap β j b - gap β j a)) =
      ∑ r, (wt β r - wt β (switch i j r)) * excess i j a b r := by
  have e : (∑ r, wt β r * excess i j a b r) =
      ∑ r, -(wt β (switch i j r) * excess i j a b r) := by
    symm
    apply Fintype.sum_bijective _ (inv_switch i j).bijective
    intro r
    simp only [excess,switch_l,switch_r]
    ring
  have q : gap β i b - gap β i a - (gap β j b - gap β j a) =
      ∑ r, wt β r * excess i j a b r := by
    simp only [gap,← sum_sub_distrib]
    refine Fintype.sum_congr _ _ fun r => ?_
    unfold excess; ring
  simp only [sub_mul,sum_sub_distrib]
  rw [q]
  rw [sum_neg_distrib] at e
  linarith only [e]

theorem excess_sign {β : ℝ} (hb : 0 < β) {i j a b : Fin n} (h : i < j)
    (g : a ≤ b) (r : Rank n) :
    0 ≤ (wt β r - wt β (switch i j r)) * excess i j a b r := by
  rcases le_total (r i) (r j) with e|e
  · apply mul_nonneg (sub_nonneg.mpr (switch_wt hb h r e))
    unfold excess
    linarith only [foot_monge e g]
  · have e' : switch i j r i ≤ switch i j r j := by simpa using e
    have w := switch_wt hb h (switch i j r) e'
    rw [inv_switch i j r] at w
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr w)
    unfold excess
    linarith only [foot_monge e g]

theorem expected_monge {β : ℝ} (hb : 0 < β) {i j a b : Fin n} (h : i ≤ j)
    (g : a ≤ b) : gap β j b - gap β j a ≤ gap β i b - gap β i a := by
  rcases h.eq_or_lt with e|e
  · subst j; exact le_rfl
  have q := sum_nonneg (s := univ) (fun r _ => excess_sign hb e g r)
  rw [← excess_identity] at q
  linarith

theorem strict_swap {β : ℝ} (hb : 0 < β) {i j : Fin n} (h : i < j) :
    0 < gap β i j + gap β j i := by
  have p : 0 < (wt β (1 : Rank n) - wt β (switch i j 1)) * excess i j i j 1 := by
    apply mul_pos
    · apply sub_pos.mpr
      unfold wt
      rw [Real.exp_lt_exp,cost_self,mul_zero]
      apply mul_neg_of_neg_of_pos (neg_neg_of_pos hb)
      apply cost_pos
      intro eq
      have q := DFunLike.congr_fun eq i
      simp only [switch_l,Equiv.Perm.one_apply] at q
      exact h.ne' q
    · simp only [excess,Equiv.Perm.one_apply,distF_self]
      linarith only [distF_pos h.ne,distF_pos h.ne']
  have k := sum_pos' (fun r _ => excess_sign hb h h.le r) ⟨1,mem_univ _,p⟩
  rw [← excess_identity,gap_self,gap_self] at k
  linarith

theorem left_gap {β : ℝ} (hb : 0 < β) {i j : Fin n} (h : i ≤ i.rev) (e : Outer i j) :
    0 < gap β i j := by
  rcases e with ⟨l,_⟩|⟨r,s⟩
  · exact left_outward β h l
  have q : i.rev ≤ j := by
    change i.rev.val ≤ j.val
    rw [Fin.val_rev]; omega
  have k : 0 ≤ gap β i i.rev ∧ (i < i.rev → 0 < gap β i i.rev) := by
    rcases h.eq_or_lt with a|a
    · rw [← a]
      simp
    have u := strict_swap hb a
    have v := gap_reflect β i i.rev
    rw [Fin.rev_rev] at v
    rw [v] at u
    exact ⟨by linarith,fun _ => by linarith⟩
  rcases q.eq_or_lt with p|p
  · subst j
    exact k.2 r
  have f : j.rev < i := by simpa using (Fin.rev_lt_rev.mpr p)
  have y := left_outward β h f
  rw [← gap_reflect β i j.rev, Fin.rev_rev] at y
  have u := expected_monge hb h p.le
  rw [gap_self] at u
  linarith [k.1]

/-- The population L1 loss at any outer alternative is strictly larger. -/
theorem gap_pos {β : ℝ} (hb : 0 < β) {i j : Fin n} (e : Outer i j) :
    0 < gap β i j := by
  rcases le_total i i.rev with h|h
  · exact left_gap hb h e
  rw [← gap_reflect]
  apply left_gap hb (by simpa using h)
  rcases e with ⟨a,b⟩|⟨a,b⟩
  · right
    exact ⟨Fin.rev_lt_rev.mpr a,by simp only [Fin.val_rev]; omega⟩
  · left
    exact ⟨Fin.rev_lt_rev.mpr a,by simp only [Fin.val_rev]; omega⟩

end
end PM
