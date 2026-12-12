import PMRelabel

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology
variable {n : ℕ}

def regret (X : Score n) (o : Rank n) :=
  univ.sup' univ_nonempty (ELBO X) - ELBO X o

theorem regret_bounds (X : Score n) (o : Rank n) :
    0 ≤ regret X o ∧ regret X o ≤ KL X o := by
  constructor
  · exact sub_nonneg.mpr (le_sup' (ELBO X) (mem_univ o))
  · unfold regret
    apply sub_le_iff_le_add.mpr
    refine sup'_le _ _ (fun p _ => ?_)
    rw [elbo_identity,elbo_identity]
    linarith only [KL_nonneg X p]

/-- Constants are chosen before the true consensus, sample path and order.
The same eventual threshold works for all V-order tie choices. -/
theorem rate (n : ℕ) {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ρ : Rank n) (R : ℕ → Rank n), TypicalAt β ρ R →
      ∀ᶠ N in atTop, ∀ o, VAt ρ o →
        KL (scores β R N) o ≤ errorBound n (c*N) (scale n β * N) := by
  obtain ⟨c,hc,h⟩ := common_margin n hb
  refine ⟨c,hc,fun ρ R e => ?_⟩
  filter_upwards [h _ e.center] with N hN
  intro o ho
  have q := (finite_KL (o := ρ * o) ho hN (sample_spread hb _ _)).2
  rw [scores_relabel,KL_relabel] at q
  exact q

theorem rate_zero (n : ℕ) (β : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => errorBound n (c*N) (scale n β * N)) atTop (𝓝 0) := by
  have z : Tendsto (fun N : ℕ => c * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have v := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp z).const_mul
    ((n.factorial-1 : ℕ):ℝ)
  have w := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp z).const_mul
    ((n:ℝ)*((n-1:ℕ):ℝ)*scale n β / c)
  have h := v.add w
  simp only [Function.comp_def,pow_zero,pow_one,one_mul,mul_zero,add_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun N => by
    unfold errorBound
    field_simp)

/-- The joint KL and the absolute regret against the best finite-N
ordering both tend to zero on every path with the true frequencies. -/
theorem optimal {β : ℝ} (hb : 0 < β) {ρ : Rank n} {R : ℕ → Rank n}
    (e : TypicalAt β ρ R) {o : Rank n} (ho : VAt ρ o) :
    Tendsto (fun N => KL (scores β R N) o) atTop (𝓝 0) ∧
    Tendsto (fun N => regret (scores β R N) o) atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := rate n hb
  have k : Tendsto (fun N => KL (scores β R N) o) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun N => KL_nonneg _ _)
      ((h ρ R e).mono fun N hn => hn o ho) (rate_zero n β hc)
  exact ⟨k,squeeze_zero' (Eventually.of_forall fun N => (regret_bounds _ _).1)
    (Eventually.of_forall fun N => (regret_bounds _ _).2) k⟩

theorem population_center_pos (hn : 2 ≤ n) {β : ℝ} (hb : 0 < β) :
    0 < L (population n β) 1 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : Equiv.swap i j ≠ 1 := by
    intro q
    have u := DFunLike.congr_fun q i
    rw [Equiv.swap_apply_left,Equiv.Perm.one_apply] at u
    exact (show j ≠ i from by simp [i,j]) u
  rw [aggregate]
  apply mul_pos hb
  apply div_pos _ (total_pos _ _)
  exact sum_pos' (fun r _ => mul_nonneg (wt_pos _ _).le (cost_nonneg _ _))
    ⟨Equiv.swap i j,mem_univ _,mul_pos (wt_pos _ _) (cost_pos e)⟩

/-- Literal uncentered Eq. (8) degenerates for every fixed ordering as soon
as there are at least two items. In particular the order is unrestricted. -/
theorem raw_limit (hn : 2 ≤ n) {β : ℝ} (hb : 0 < β) {ρ : Rank n} {R : ℕ → Rank n}
    (e : TypicalAt β ρ R) (o : Rank n) :
    Tendsto (fun N => ELBO (scores β R N) o) atTop atBot := by
  let a := L (population n β) 1 / 2
  have ha : 0 < a := half_pos (population_center_pos hn hb)
  have hL := (e.center.loss 1).eventually_const_lt (half_lt_self (population_center_pos hn hb))
  obtain ⟨c,hc,h⟩ := common_margin n hb
  have z : Tendsto (fun N : ℕ => a * N) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have k : Tendsto (fun N : ℕ => -(a*N) + ((n.factorial-1:ℕ):ℝ)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp z).atBot_add tendsto_const_nhds
  apply tendsto_atBot_mono' atTop _ k
  filter_upwards [hL, h _ e.center,eventually_gt_atTop 0] with N hN m pos
  have v : a*N < L (scores β (centered ρ R) N) 1 :=
    (lt_div_iff₀ (by positivity)).mp hN
  have b := log_bound _ m.2
  rw [scores_relabel,Z_relabel] at b
  rw [scores_relabel] at v
  have y : Real.exp (-(c*N)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  have t := mul_le_mul_of_nonneg_left y (show 0 ≤ ((n.factorial-1:ℕ):ℝ) by positivity)
  rw [elbo_identity]
  linarith only [b,v,t,KL_nonneg (scores β R N) o]

end
end PM
