import PMRows

namespace PM
noncomputable section
open Finset
open scoped Classical

/-- X is the matrix of total row losses, including the factor α/n. -/
abbrev Score (n : ℕ) := Fin n → Fin n → ℝ
variable {n : ℕ}
def L (X : Score n) (s : Rank n) := ∑ i, X i (s i)
def Z (X : Score n) := ∑ s, Real.exp (-L X s)
def P (X : Score n) (s : Rank n) := Real.exp (-L X s) / Z X

/-- o(k) is the item sampled at time k. Along a full path s the available
ranks are exactly {s(o(j)):j≥k}, regardless of the unvisited part of s. -/
def denom (X : Score n) (o s : Rank n) (k : Fin n) :=
  ∑ j ∈ unseen k, Real.exp (-X (o k) (s (o j)))
def transP (X : Score n) (o s : Rank n) (k : Fin n) :=
  Real.exp (-X (o k) (s (o k))) / denom X o s k
def proposal (X : Score n) (o s : Rank n) := ∏ k, transP X o s k
def seqZ (X : Score n) (o s : Rank n) := ∏ k, denom X o s k
def ELBO (X : Score n) (o : Rank n) := ∑ s, proposal X o s * Real.log (seqZ X o s)
def KL (X : Score n) (o : Rank n) :=
  ∑ s, proposal X o s * Real.log (proposal X o s / P X s)

/-- Equality of available rank sets, in complement form. -/
theorem available (o s : Rank n) (k a : Fin n) :
    (∃ j ∈ unseen k, s (o j) = a) ↔ ¬∃ j : Fin n, j.val < k.val ∧ s (o j) = a := by
  constructor
  · rintro ⟨j,hj,rfl⟩ ⟨l,hl,eq⟩
    have := o.injective (s.injective eq)
    exact (not_lt.mpr (mem_unseen.mp hj)) (this ▸ hl)
  · intro h
    obtain ⟨j,hj⟩ := (s * o).surjective a
    have e : s (o j) = a := hj
    exact ⟨j,mem_unseen.mpr (le_of_not_gt (fun p => h ⟨j,p,e⟩)),e⟩

theorem Z_pos (X : Score n) : 0 < Z X :=
  sum_pos (fun _ _ => Real.exp_pos _) ⟨1,mem_univ _⟩
theorem P_pos (X : Score n) (s : Rank n) : 0 < P X s :=
  div_pos (Real.exp_pos _) (Z_pos X)
theorem P_sum (X : Score n) : ∑ s, P X s = 1 := by
  simp only [P,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (Z_pos X).ne'

theorem denom_pos (X : Score n) (o s : Rank n) (k : Fin n) :
    0 < denom X o s k := sum_pos (fun _ _ => Real.exp_pos _) ⟨k,by simp⟩
theorem transP_pos (X : Score n) (o s : Rank n) (k : Fin n) :
    0 < transP X o s k := div_pos (Real.exp_pos _) (denom_pos X o s k)
theorem transP_le (X : Score n) (o s : Rank n) (k : Fin n) :
    transP X o s k ≤ 1 := by
  rw [transP,div_le_one (denom_pos X o s k)]
  exact single_le_sum (f := fun j => Real.exp (-X (o k) (s (o j))))
    (fun _ _ => (Real.exp_pos _).le) (show k ∈ unseen k by simp)

theorem proposal_pos (X : Score n) (o s : Rank n) : 0 < proposal X o s :=
  prod_pos (fun _ _ => transP_pos _ _ _ _)
theorem proposal_le (X : Score n) (o s : Rank n) : proposal X o s ≤ 1 :=
  prod_le_one (fun _ _ => (transP_pos _ _ _ _).le) (fun _ _ => transP_le _ _ _ _)
theorem seqZ_pos (X : Score n) (o s : Rank n) : 0 < seqZ X o s :=
  prod_pos (fun _ _ => denom_pos _ _ _ _)

theorem proposal_eq (X : Score n) (o s : Rank n) :
    proposal X o s = Real.exp (-L X s) / seqZ X o s := by
  unfold proposal transP seqZ L
  rw [prod_div_distrib,← Real.exp_sum,sum_neg_distrib,Equiv.sum_comp o (fun i => X i (s i))]

def partialQ (X : Score n) (o s : Rank n) (t : ℕ) :=
  ∏ k ∈ univ.filter (fun k : Fin n => k.val<t), transP X o s k

theorem partial_step (X : Score n) (o s : Rank n) (k : Fin n) :
    partialQ X o s (k.val+1) = transP X o s k * partialQ X o s k.val := by
  have e : univ.filter (fun j : Fin n => j.val<k.val+1) =
      insert k (univ.filter (fun j => j.val < k.val)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  unfold partialQ
  rw [e,prod_insert (by simp)]

theorem switch_item (o s : Rank n) (k u j : Fin n) :
    switch (o k) (o u) s (o j) = s (o ((Equiv.swap k u) j)) := by
  simp [switch, Equiv.swap_apply_def,apply_ite o]

theorem denom_switch (X : Score n) (o s : Rank n) {k u i : Fin n}
    (hu : u ∈ unseen k) (hi : i.val ≤ k.val) :
    denom X o (switch (o k) (o u) s) i = denom X o s i := by
  unfold denom
  apply sum_bijective _ (Equiv.swap k u).bijective
  · intro j
    simp only [mem_unseen]
    have := swap_below hi (hi.trans (mem_unseen.mp hu)) j
    omega
  · intro j _
    rw [switch_item]

theorem partial_switch (X : Score n) (o s : Rank n) {k u : Fin n} (hu : u ∈ unseen k) :
    partialQ X o (switch (o k) (o u) s) k.val = partialQ X o s k.val := by
  apply prod_congr rfl
  intro i hi
  have a := (mem_filter.mp hi).2
  have b := mem_unseen.mp hu
  have t : i ≠ k := by intro e; subst i; omega
  have w : i ≠ u := by intro e; subst i; omega
  unfold transP
  rw [denom_switch X o s hu (le_of_lt a),switch_item,Equiv.swap_apply_of_ne_of_ne t w]

theorem partial_average (X : Score n) (o s : Rank n) (k : Fin n) :
    ∑ u ∈ unseen k, partialQ X o (switch (o k) (o u) s) (k.val+1) =
      partialQ X o s k.val := by
  calc
    _ = ∑ u ∈ unseen k, Real.exp (-X (o k) (s (o u))) / denom X o s k *
          partialQ X o s k.val := by
      refine sum_congr rfl (fun u hu => ?_)
      rw [partial_step,partial_switch X o s hu,transP,denom_switch X o s hu (le_refl _),switch_l]
    _ = _ := by
      simp only [div_eq_mul_inv,← sum_mul]
      change denom X o s k * (denom X o s k)⁻¹ * _ = _
      rw [mul_inv_cancel₀ (denom_pos X o s k).ne',one_mul]

theorem partial_total (X : Score n) (o : Rank n) {t : ℕ} (ht : t ≤ n) :
    (∑ s, partialQ X o s t) = ((n-t).factorial:ℝ) := by
  induction t with
  | zero => simp [partialQ,Rank,Fintype.card_perm]
  | succ t ih =>
    let k : Fin n := ⟨t,ht⟩
    have H : ((n-t:ℕ):ℝ) * (∑ s, partialQ X o s (t+1)) = ((n-t).factorial : ℝ) := by
      rw [← ih (by omega)]
      conv_rhs =>
        arg 2; ext s
        rw [← partial_average X o s k]
      rw [sum_comm]
      have e : ∀ u ∈ unseen k, (∑ s, partialQ X o (switch (o k) (o u) s) (k.val+1)) =
          ∑ s, partialQ X o s (t+1) := by
        intro u _
        apply Fintype.sum_bijective _ (inv_switch (o k) (o u)).bijective
        exact fun _ => rfl
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_unseen]
    apply mul_left_cancel₀ (show ((n-t:ℕ):ℝ) ≠ 0 from by
      exact_mod_cast (show n-t ≠ 0 by omega))
    rw [H,show n-t = (n-(t+1))+1 by omega,Nat.factorial_succ,Nat.cast_mul]

theorem proposal_sum (X : Score n) (o : Rank n) : ∑ s, proposal X o s = 1 := by
  simpa [partialQ,proposal] using partial_total X o (le_refl n)

end
end PM
