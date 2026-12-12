import PMPopulation

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology
variable {n : ℕ}

/-- First N observed rankings. The temperature factor β is included. -/
def scores (β : ℝ) (R : ℕ → Rank n) (N : ℕ) : Score n := fun i j =>
  β * ∑ t ∈ range N, distF (R t i) j

def freq (R : ℕ → Rank n) (N : ℕ) (r : Rank n) :=
  (∑ t ∈ range N, mark (R t = r)) / (N : ℝ)

/-- The pathwise input. For iid finite observations this holds simultaneously
for every r almost surely by the ordinary strong law on indicators. -/
def Typical (β : ℝ) (R : ℕ → Rank n) : Prop :=
  ∀ r : Rank n, Tendsto (fun N => freq R N r) atTop (𝓝 (wt β r / total n β))

theorem sample_loss (β : ℝ) (R : ℕ → Rank n) (N : ℕ) (s : Rank n) :
    L (scores β R N) s = β * ∑ t ∈ range N, cost (R t) s := by
  simp only [L,scores,cost,← mul_sum]
  rw [sum_comm]

theorem distF_le (i j : Fin n) : distF i j ≤ ((n-1:ℕ):ℝ) := by
  have a : (i.val:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show i.val ≤ n-1 by omega)
  have b : (j.val:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show j.val ≤ n-1 by omega)
  exact abs_sub_le_iff.mpr ⟨by linarith [(show 0 ≤ (j.val:ℝ) by positivity)],
    by linarith [(show 0 ≤ (i.val:ℝ) by positivity)]⟩

def scale (n : ℕ) (β : ℝ) := β * n * ((n-1 : ℕ) : ℝ)

theorem sample_spread {β : ℝ} (hb : 0 < β) (R : ℕ → Rank n) (N : ℕ) (s : Rank n) :
    L (scores β R N) s - L (scores β R N) 1 ≤ scale n β * N := by
  rw [sample_loss,sample_loss,← mul_sub,← sum_sub_distrib]
  have h : ∀ t ∈ range N, cost (R t) s - cost (R t) 1 ≤ (n:ℝ)*((n-1:ℕ):ℝ) := by
    intro t _
    apply le_trans (sub_le_self _ (cost_nonneg _ _))
    unfold cost
    simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
      sum_le_sum (s := univ) (fun i _ => distF_le (R t i) (s i))
  have k := mul_le_mul_of_nonneg_left (sum_le_sum h) hb.le
  rw [sum_const,nsmul_eq_mul,card_range] at k
  unfold scale
  linarith only [k]

theorem freq_row (R : ℕ → Rank n) (N : ℕ) (i j : Fin n) :
    (∑ r, freq R N r * distF (r i) j) =
      (∑ t ∈ range N, distF (R t i) j) / (N:ℝ) := by
  simp only [freq,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_assoc]
  calc
    _ = ∑ r, mark (R t = r) * (distF (r i) j * (N:ℝ)⁻¹) := by
      refine Fintype.sum_congr _ _ fun r => ?_
      ring
    _ = _ := mark_sum_one' _ (fun r : Rank n => distF (r i) j * (N:ℝ)⁻¹)

theorem Typical.row {β : ℝ} {R : ℕ → Rank n} (h : Typical β R) (i j : Fin n) :
    Tendsto (fun N => scores β R N i j / (N:ℝ)) atTop (𝓝 (population n β i j)) := by
  have k := (tendsto_finsetSum (f := fun r N => freq R N r * distF (r i) j)
    (a := fun r : Rank n => wt β r / total n β * distF (r i) j)
    univ (fun r _ => (h r).mul_const _)).const_mul β
  simp only [freq_row,← mul_div_assoc] at k
  have e : (∑ r, wt β r / total n β * distF (r i) j) =
      (∑ r, wt β r * distF (r i) j) / total n β := by
    simp only [div_eq_mul_inv,sum_mul]
    exact Fintype.sum_congr _ _ fun r => by ring
  rw [e] at k
  exact k

theorem Typical.loss {β : ℝ} {R : ℕ → Rank n} (h : Typical β R) (s : Rank n) :
    Tendsto (fun N => L (scores β R N) s / (N:ℝ)) atTop (𝓝 (L (population n β) s)) := by
  have k := tendsto_finsetSum (f := fun i N => scores β R N i (s i) / (N:ℝ))
    (a := fun i => population n β i (s i)) univ (fun i _ => h.row _ _)
  simpa only [L,div_eq_mul_inv,← sum_mul] using k

theorem common_margin (n : ℕ) {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ → Rank n, Typical β R →
      ∀ᶠ N in atTop, Margin (scores β R N) (c*N) := by
  obtain ⟨c,hc,hr,hs⟩ := margins n hb
  refine ⟨c,hc,fun R h => ?_⟩
  have u : ∀ᶠ N in atTop, ∀ i j, Outer i j →
      c*N ≤ scores β R N i j - scores β R N i i := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : Outer i j
    · have k := ((h.row i j).sub (h.row i i)).eventually_const_lt (hr i j e)
      filter_upwards [k,eventually_gt_atTop 0] with N hv hn
      intro _
      rw [div_sub_div_same,lt_div_iff₀ (by positivity)] at hv
      exact hv.le
    · exact Eventually.of_forall fun _ he => (e he).elim
  have v : ∀ᶠ N in atTop, ∀ s ≠ 1, c*N ≤ L (scores β R N) s - L (scores β R N) 1 := by
    apply eventually_all.mpr
    intro s
    by_cases e : s ≠ 1
    · have k := ((h.loss s).sub (h.loss 1)).eventually_const_lt (hs s e)
      filter_upwards [k,eventually_gt_atTop 0] with N hv hn
      intro _
      rw [div_sub_div_same,lt_div_iff₀ (by positivity)] at hv
      exact hv.le
    · exact Eventually.of_forall fun _ he => (e he).elim
  exact u.and v

end
end PM
