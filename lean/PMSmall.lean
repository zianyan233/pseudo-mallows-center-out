import PMConclusion

/-! Strictly inward choices are preferable at small scales. The proof
uses an exact uniform-rank identity and a perturbation bound, with no
limiting interchange. -/
namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

def uniformCost (n i : ℕ) := ∑ k ∈ range n, |(k:ℝ) - (i:ℝ)|

theorem uniform_step {i : ℕ} (h : i < n) :
    uniformCost n (i+1) - uniformCost n i = 2 * ((i:ℝ)+1) - n := by
  have e : (range n).filter (fun k => k < i+1) = range (i+1) := by
    ext k; simp only [mem_filter,mem_range]; omega
  unfold uniformCost
  rw [← sum_sub_distrib]
  calc
    _ = ∑ k ∈ range n, (2 * mark (k < i+1) - 1) := by
      apply sum_congr rfl
      intro k _
      rw [Nat.cast_add,Nat.cast_one]
      by_cases t : k < i+1
      · have ht : (k:ℝ) ≤ i := by exact_mod_cast (show k ≤ i by omega)
        rw [mark_yes t,abs_of_nonpos (by linarith : (k:ℝ) - (i+1) ≤ 0),
          abs_of_nonpos (sub_nonpos.mpr ht)]
        ring
      · have ht : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
        rw [mark_no t,abs_of_nonneg (sub_nonneg.mpr ht),
          abs_of_nonneg (by linarith : 0 ≤ (k:ℝ) - i)]
        ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_mark, e, card_range, sum_const, card_range]
      simp

theorem uniform_formula (i : ℕ) (h : i ≤ n) :
    uniformCost n i = uniformCost n 0 + (i:ℝ)*((i:ℝ)+1-n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e := uniform_step (show i < n from h)
    rw [ih (by omega)] at e
    rw [Nat.cast_succ]
    linarith

theorem uniform_sep {i j : Fin n} (inner : radius j < radius i) :
    uniformCost n j.val - uniformCost n i.val ≤ -distF i j := by
  rw [uniform_formula _ j.isLt.le, uniform_formula _ i.isLt.le]
  unfold distF
  unfold radius at inner
  rcases lt_or_ge i.val j.val with h|h
  · have e : (i.val:ℝ) < j.val := by exact_mod_cast h
    have b : (i.val:ℝ) + j.val + 2 ≤ n := by
      exact_mod_cast (show i.val+j.val+2 ≤ n by omega)
    rw [abs_of_neg (sub_neg.mpr e)]
    linarith only [mul_nonneg (sub_nonneg.mpr e.le) (sub_nonneg.mpr b)]
  · have e : (j.val:ℝ) ≤ i.val := by exact_mod_cast h
    have b : (n:ℝ) ≤ i.val + (j.val:ℝ) := by
      exact_mod_cast (show n ≤ i.val+j.val by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    linarith only [mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr b)]

theorem uniform_row (f : Fin n → ℝ) (i : Fin n) :
    (n:ℝ) * (∑ r : Rank n, f (r i)) = ∑ _r : Rank n, (∑ v : Fin n, f v) := by
  have same : ∀ k : Fin n, (∑ r : Rank n, f (r i)) = ∑ r : Rank n, f (r k) := by
    intro k
    apply Fintype.sum_bijective _ (inv_switch i k).bijective
    intro r
    rw [switch_r]
  calc
    _ = ∑ _k : Fin n, ∑ r : Rank n, f (r i) := by simp
    _ = ∑ k : Fin n, ∑ r : Rank n, f (r k) := Fintype.sum_congr _ _ same
    _ = _ := by
      rw [sum_comm]
      exact Fintype.sum_congr _ _ (fun r => Equiv.sum_comp r f)

theorem uniform_bound {i j : Fin n} (inner : radius j < radius i) :
    (n:ℝ)*gap 0 i j ≤ ∑ _r : Rank n, -distF i j := by
  simp only [gap,wt,neg_zero,zero_mul,Real.exp_zero,one_mul]
  rw [uniform_row (fun a => distF a j - distF a i) i]
  apply sum_le_sum
  intro r _
  rw [sum_sub_distrib]
  unfold distF
  rw [Fin.sum_univ_eq_sum_range (fun a => |(a:ℝ) - j.val|) n,
    Fin.sum_univ_eq_sum_range (fun a => |(a:ℝ) - i.val|) n]
  exact uniform_sep inner

/-- For α n² < 1 every weight departs from 1 by less than 1/n. -/
theorem tilt_bound (hn : 0 < n) {α : ℝ} (ha : 0 < α) (small : α*(n:ℝ)^2 < 1)
    (r : Rank n) :
    0 ≤ 1 - wt (α/n) r ∧ (n:ℝ) * (1 - wt (α/n) r) < 1 := by
  have npos : 0 < (n:ℝ) := by positivity
  have b : 0 < α / (n:ℝ) := div_pos ha npos
  have c : cost r 1 ≤ (n:ℝ)^2 := by
    have e : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show n-1 ≤ n by omega)
    have u := sum_le_sum (s := univ) (fun i _ => (distF_le (r i) i).trans e)
    simpa only [cost,Equiv.Perm.one_apply,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,pow_two] using u
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr b.le) (cost_nonneg _ _)))
  have z : 1 - wt (α/n) r ≤ α / (n:ℝ) * cost r 1 := by
    unfold wt
    linarith only [Real.add_one_le_exp (-(α / (n:ℝ)) * cost r 1)]
  calc
    _ ≤ (n:ℝ) * (α / (n:ℝ) * cost r 1) := mul_le_mul_of_nonneg_left z npos.le
    _ = α * cost r 1 := by field_simp
    _ ≤ α * (n:ℝ)^2 := mul_le_mul_of_nonneg_left c ha.le
    _ < _ := small

theorem strict_inward_gap {α : ℝ} (ha : 0 < α) (small : α*(n:ℝ)^2 < 1)
    {i j : Fin n} (inner : radius j < radius i) : gap (α/n) i j < 0 := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hd : 0 < distF i j := distF_pos (by rintro rfl; exact (lt_irrefl _ inner))
  have point : ∀ r : Rank n,
      (n:ℝ) * (wt (α/n) r * (distF (r i) j - distF (r i) i)) <
      (n:ℝ) * (wt 0 r * (distF (r i) j - distF (r i) i)) + distF i j := by
    intro r
    have reverse : distF (r i) i - distF (r i) j ≤ distF i j := by
      unfold distF
      linarith only [abs_sub_le ((r i).val:ℝ) j.val i.val,abs_sub_comm (i.val:ℝ) j.val]
    obtain ⟨lo,hi⟩ := tilt_bound hn ha small r
    have first := mul_le_mul_of_nonneg_left reverse
      (mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) lo)
    have last := mul_lt_mul_of_pos_right hi hd
    rw [show wt 0 r = 1 by simp [wt]]
    linarith only [first,last]
  have t : (n:ℝ) * gap (α/n) i j < (n:ℝ) * gap 0 i j + ∑ _r : Rank n, distF i j := by
    unfold gap
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_lt_sum (fun r _ => (point r).le) ⟨1,mem_univ _,point 1⟩
  have b := uniform_bound inner
  rw [sum_neg_distrib] at b
  exact neg_of_mul_neg_right (by linarith only [b,t] : (n:ℝ) * gap (α/n) i j < 0)
    (Nat.cast_nonneg _)

theorem strict_inward_population {α : ℝ} (ha : 0 < α) (small : α*(n:ℝ)^2 < 1)
    {i j : Fin n} (inner : radius j < radius i) :
    population n (α/n) i j < population n (α/n) i i := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply sub_neg.mp
  unfold population
  rw [← mul_sub,div_sub_div_same,← sum_sub_distrib]
  simp only [← mul_sub]
  exact mul_neg_of_pos_of_neg (by positivity)
    (div_neg_of_neg_of_pos (strict_inward_gap ha small inner) (total_pos _ _))

theorem weak_inversion_explicit {α : ℝ} (ha : 0 < α) (small : α*(n:ℝ)^2 < 1)
    {o : Rank n} (ho : ¬ VOrder o) :
    ∃ i j : Fin n, i.val < j.val ∧
      population n (α/n) (o i) (o j) < population n (α/n) (o i) (o i) := by
  unfold VOrder at ho
  push Not at ho
  obtain ⟨i,j,hij,h⟩ := ho
  exact ⟨i,j,hij,strict_inward_population ha small h⟩

theorem weak_inversion (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : ℝ, 0 < α → α < a → ∀ o : Rank n, ¬ VOrder o →
    ∃ i j : Fin n, i.val < j.val ∧
      population n (α/n) (o i) (o j) < population n (α/n) (o i) (o i) := by
  refine ⟨1/((n:ℝ)^2+1),by positivity,?_⟩
  intro α ha h o ho
  rw [lt_div_iff₀ (by positivity)] at h
  exact weak_inversion_explicit ha (by linarith) ho

end
end PM
