import PMConclusion

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology
variable {n : ℕ}

/-- Pick one admissible tie choice. The zero-based priority of the left
member of a tied pair is its radius minus one; the right uses its radius. -/
def priority (i : Fin n) : Fin n :=
  ⟨if 2*i.val+1 < n then n-(2*i.val+1)-1 else 2*i.val+1-n, by split <;> omega⟩

theorem priority_injective : Function.Injective (priority (n := n)) := by
  intro i j e
  apply Fin.ext
  have v := congrArg Fin.val e
  simp only [priority] at v
  split_ifs at v <;> omega

theorem exists_V (ρ : Rank n) : ∃ o, VAt ρ o := by
  let p : Rank n := Equiv.ofBijective priority priority_injective.bijective_of_finite
  have h : VOrder p.symm := by
    intro i j hij
    have q : (priority (p.symm i)).val < (priority (p.symm j)).val := by
      change (p (p.symm i)).val < (p (p.symm j)).val
      rwa [p.apply_symm_apply,p.apply_symm_apply]
    unfold radius
    simp only [priority] at q
    split_ifs at q <;> omega
  exact ⟨ρ⁻¹ * p.symm, by simpa only [VAt,← mul_assoc,mul_inv_cancel,one_mul] using h⟩

theorem proposal_step_le (X : Score n) (o : Rank n) (i : Fin n) :
    proposal X o 1 ≤ transP X o 1 i := by
  unfold proposal
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (transP_pos _ _ _ _).le
    (prod_le_one (fun _ _ => (transP_pos _ _ _ _).le) (fun _ _ => transP_le _ _ _ _))

theorem proposal_inversion (X : Score n) (o : Rank n) {i j : Fin n} (h : i.val < j.val) :
    proposal X o 1 ≤ Real.exp (X (o i) (o j) - X (o i) (o i)) := by
  apply le_trans (proposal_step_le X o i)
  have he : Real.exp (-X (o i) (o j)) ≤ denom X o 1 i :=
    single_le_sum (f := fun l => Real.exp (-X (o i) (o l)))
      (fun _ _ => (Real.exp_pos _).le) (show j ∈ unseen i from mem_unseen.mpr h.le)
  change Real.exp (-X (o i) (o i)) / denom X o 1 i ≤ _
  rw [div_le_iff₀ (denom_pos _ _ _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem KL_lower {X : Score n} (o : Rank n) {d : ℝ}
    (h : ∀ s ≠ 1, d ≤ L X s - L X 1) :
    (1 - proposal X o 1)*d - (n.factorial : ℝ) ≤ KL X o := by
  have hZ : -L X 1 ≤ Real.log (Z X) := by
    have hh : Real.exp (-L X 1) ≤ Z X :=
      single_le_sum (f := fun s => Real.exp (-L X s))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ 1)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hh
  have k : ∀ s, (proposal X o s - mark (s=1)*proposal X o 1)*d - 1 ≤
      proposal X o s * Real.log (proposal X o s / P X s) := by
    intro s
    have p := proposal_pos X o s
    have r := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr p)) p.le
    rw [Real.log_inv,mul_sub,mul_inv_cancel₀ p.ne'] at r
    rw [Real.log_div p.ne' (P_pos X s).ne',P,Real.log_div (Real.exp_pos _).ne'
      (Z_pos X).ne',Real.log_exp]
    have v := mul_le_mul_of_nonneg_left hZ p.le
    by_cases e : s = 1
    · subst s
      rw [mark_yes rfl]
      linarith only [p,r,v]
    · rw [mark_no e]
      linarith only [p,r,v,mul_le_mul_of_nonneg_left (h s e) p.le]
  have q := sum_le_sum (s := univ) (fun s _ => k s)
  have f : (∑ i : Rank n, mark (i=1)) = 1 := by
    simpa using (mark_sum_one 1 (fun _ : Rank n => (1:ℝ)))
  simp only [sum_sub_distrib,← sum_mul,proposal_sum,one_mul,f,sum_const,nsmul_eq_mul,mul_one,
    card_univ] at q
  have y : Fintype.card (Rank n) = n.factorial := by simp [Rank,Fintype.card_perm]
  rw [y] at q
  exact q

def Bad (n : ℕ) (β : ℝ) (o : Rank n) : Prop :=
  ∃ i j : Fin n, i.val < j.val ∧ population n β (o i) (o j) < population n β (o i) (o i)

theorem inversion_zero {β : ℝ} {R : ℕ → Rank n} (h : Typical β R)
    {o : Rank n} (bad : Bad n β o) :
    Tendsto (fun N => proposal (scores β R N) o 1) atTop (𝓝 0) := by
  obtain ⟨i,j,hij,v⟩ := bad
  let a := (population n β (o i) (o i) - population n β (o i) (o j))/2
  have ha : 0 < a := half_pos (sub_pos.mpr v)
  have k := ((h.row (o i) (o i)).sub (h.row (o i) (o j))).eventually_const_lt
    (half_lt_self (sub_pos.mpr v))
  have t : Tendsto (fun N : ℕ => a * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have e : Tendsto (fun N : ℕ => Real.exp (-(a*N))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp t)
  refine squeeze_zero' (Eventually.of_forall fun N => (proposal_pos _ _ _).le) ?_ e
  filter_upwards [k,eventually_gt_atTop 0] with N hv hn
  rw [div_sub_div_same,lt_div_iff₀ (by positivity)] at hv
  apply (proposal_inversion (scores β R N) o hij).trans
  rw [Real.exp_le_exp]
  unfold a
  linarith only [hv]

theorem inversion_linear {β : ℝ} (hb : 0 < β) {R : ℕ → Rank n} (h : Typical β R)
    {o : Rank n} (bad : Bad n β o) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c*N - (n.factorial:ℝ) ≤ KL (scores β R N) o := by
  obtain ⟨c,hc,v⟩ := common_margin n hb
  refine ⟨c/2,half_pos hc,?_⟩
  have z := inversion_zero h bad
  filter_upwards [v R h, z.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with N hm he
  apply le_trans _ (KL_lower o hm.2)
  linarith only [mul_le_mul_of_nonneg_right he.le (show 0 ≤ c*N by positivity)]

theorem inversion_diverges {β : ℝ} (hb : 0 < β) {ρ : Rank n} {R : ℕ → Rank n}
    (h : TypicalAt β ρ R) {o : Rank n} (bad : Bad n β (ρ * o)) :
    Tendsto (fun N => KL (scores β R N) o) atTop atTop ∧
    Tendsto (fun N => regret (scores β R N) o) atTop atTop := by
  obtain ⟨c,hc,v⟩ := inversion_linear hb h.center bad
  have t : Tendsto (fun N : ℕ => c * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have w : Tendsto (fun N => KL (scores β R N) o) atTop atTop := by
    have k : Tendsto (fun N : ℕ => c*N + -(n.factorial:ℝ)) atTop atTop :=
      t.atTop_add tendsto_const_nhds
    apply tendsto_atTop_mono' atTop _ k
    filter_upwards [v] with N hv
    rwa [sub_eq_add_neg,scores_relabel,KL_relabel] at hv
  refine ⟨w,?_⟩
  obtain ⟨p,hp⟩ := exists_V ρ
  have z := (optimal hb h hp).1
  apply tendsto_atTop_mono _ (w.atTop_add z.neg)
  intro N
  have a : ELBO (scores β R N) p ≤ univ.sup' univ_nonempty (ELBO (scores β R N)) :=
    le_sup' _ (mem_univ p)
  rw [elbo_identity] at a
  unfold regret
  rw [elbo_identity]
  linarith only [a]

open MeasureTheory

/-- When every non-V ordering has one strictly negative population
margin, both limits characterize the V orders. -/
theorem classify {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {β : ℝ} (hb : 0 < β) (inv : ∀ o : Rank n, ¬VOrder o → Bad n β o)
    {ρ : Rank n} {R : ℕ → Ω → Rank n} (h : FiniteIID μ (Mallows β ρ) R) :
    ∀ᵐ ω ∂μ, ∀ o,
      (VAt ρ o ↔ Tendsto (fun N => KL (scores β (fun t => R t ω) N) o) atTop (𝓝 0)) ∧
      (VAt ρ o ↔ Tendsto (fun N => regret (scores β (fun t => R t ω) N) o) atTop (𝓝 0)) ∧
      (¬VAt ρ o → Tendsto (fun N => KL (scores β (fun t => R t ω) N) o) atTop atTop ∧
        Tendsto (fun N => regret (scores β (fun t => R t ω) N) o) atTop atTop) := by
  filter_upwards [typical_ae h] with ω e
  intro o
  have d := fun ho : ¬ VAt ρ o => inversion_diverges (o := o) hb e (inv (ρ*o) ho)
  refine ⟨⟨fun ho => (optimal hb e ho).1,?_⟩,⟨fun ho => (optimal hb e ho).2,?_⟩,d⟩
  · intro k
    by_contra hv
    exact not_tendsto_atTop_of_tendsto_nhds k (d hv).1
  · intro k
    by_contra hv
    exact not_tendsto_atTop_of_tendsto_nhds k (d hv).2

end
end PM
