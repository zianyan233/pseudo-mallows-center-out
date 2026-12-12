import PMObjective

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

/-- Twice the distance from the midpoint for a zero-based rank. -/
def radius (i : Fin n) : ℕ := (2*i.val+1-n)+(n-(2*i.val+1))

def VOrder (o : Rank n) : Prop :=
  ∀ i j : Fin n, i.val < j.val → radius (o i) ≤ radius (o j)

theorem outward_iff {i j : Fin n} : Outer i j ↔ i ≠ j ∧ radius i ≤ radius j := by
  unfold Outer radius
  simp only [Fin.lt_def,ne_eq,Fin.ext_iff]
  omega

theorem VOrder.outer {o : Rank n} (ho : VOrder o) {i j : Fin n} (h : i.val < j.val) :
    Outer (o i) (o j) :=
  outward_iff.mpr ⟨fun e => (ne_of_lt (show i < j from h)) (o.injective e),ho i j h⟩

theorem fail_prod {α : Type} (A : Finset α) (f : α → ℝ)
    (h : ∀ i, 0 ≤ f i) (g : ∀ i, f i ≤ 1) :
    1 - ∏ i ∈ A, f i ≤ ∑ i ∈ A, (1-f i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have a := prod_le_one (s := A) (fun i _ => h i) (fun i _ => g i)
    linarith only [ih, mul_nonneg (sub_nonneg.mpr (g i)) (sub_nonneg.mpr a)]

def Margin (X : Score n) (d : ℝ) : Prop :=
  (∀ i j, Outer i j → d ≤ X i j - X i i) ∧ (∀ s ≠ 1, d ≤ L X s - L X 1)

theorem first_error (X : Score n) {o : Rank n} (ho : VOrder o) {d : ℝ}
    (h : ∀ i j, Outer i j → d ≤ X i j - X i i) (i : Fin n) :
    1-transP X o 1 i ≤ ((n-1:ℕ):ℝ) * Real.exp (-d) := by
  have di := denom_pos X o 1 i
  let A := (unseen i).erase i
  let w := fun j : Fin n => Real.exp (-X (o i) (o j))
  have dsum : denom X o 1 i = w i + ∑ j ∈ A, w j :=
    (add_sum_erase _ w (show i ∈ unseen i by simp)).symm
  have wi : w i ≤ denom X o 1 i := by
    rw [dsum]; exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  have u : ∀ j ∈ A, w j ≤ Real.exp (-d) * denom X o 1 i := by
    intro j hj
    obtain ⟨hn,hu⟩ := mem_erase.mp hj
    have e : i.val < j.val := by
      have f := mem_unseen.mp hu
      exact lt_of_le_of_ne f (fun e => hn (Fin.ext e.symm))
    apply le_trans _ (mul_le_mul_of_nonneg_left wi (Real.exp_pos _).le)
    unfold w
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [h _ _ (ho.outer e)]
  have c : A.card ≤ n-1 := by
    simp only [A,card_erase_of_mem (show i ∈ unseen i by simp),card_unseen]; omega
  have q := sum_le_sum u
  rw [sum_const,nsmul_eq_mul] at q
  have r : (A.card:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast c
  have v := q.trans (mul_le_mul_of_nonneg_right r (mul_pos (Real.exp_pos _) di).le)
  change 1 - w i / denom X o 1 i ≤ _
  rw [← div_self di.ne',← sub_div,div_le_iff₀ di]
  linarith only [v,dsum]

theorem proposal_failure (X : Score n) {o : Rank n} (ho : VOrder o) {d : ℝ}
    (h : ∀ i j, Outer i j → d ≤ X i j - X i i) :
    1-proposal X o 1 ≤ (n:ℝ)*((n-1:ℕ):ℝ)*Real.exp (-d) := by
  apply le_trans (fail_prod univ (transP X o 1) (fun i => (transP_pos _ _ _ i).le)
    (fun i => transP_le _ _ _ i))
  apply le_trans (sum_le_sum (fun i _ => first_error X ho h i))
  simp [mul_assoc]

def errorBound (n : ℕ) (d B : ℝ) : ℝ :=
  (((n.factorial - 1 : ℕ) : ℝ) + (n:ℝ)*((n-1:ℕ):ℝ)*B) * Real.exp (-d)

theorem finite_KL {X : Score n} {o : Rank n} (ho : VOrder o) {d B : ℝ}
    (hm : Margin X d) (hb : ∀ s, L X s - L X 1 ≤ B) :
    0 ≤ KL X o ∧ KL X o ≤ errorBound n d B := by
  have hp := hb 1
  have hB : 0 ≤ B := by linarith
  refine ⟨KL_nonneg X o, ?_⟩
  unfold errorBound
  linarith only [KL_bound X o hb,log_bound X hm.2,
    mul_le_mul_of_nonneg_right (proposal_failure X ho hm.1) hB]

theorem finite_ELBO {X : Score n} {o : Rank n} (ho : VOrder o) {d B : ℝ}
    (hm : Margin X d) (hb : ∀ s, L X s - L X 1 ≤ B) (p : Rank n) :
    ELBO X p - ELBO X o ≤ errorBound n d B := by
  rw [elbo_identity,elbo_identity]
  linarith only [KL_nonneg X p,(finite_KL ho hm hb).2]

end
end PM
