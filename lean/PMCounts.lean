import PMShuffle

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}
private theorem observe {l h j : ℕ} {d e k : ℝ}
    (hd : d = 0 ∨ d = 1) (he : e = 0 ∨ e = 1)
    (hk : k = 0 ∨ (k = 1 ∧ d = 0 ∧ e = 0))
    (hstep : (l:ℝ) - h = 1 - d - e - k) :
    mark (l = j) = d * e * mark (j+1=h)
      + ((1-d)*(1-e)-k) * mark (h+1=j)
      + (d*(1-e)+(1-d)*e+k) * mark (h=j) := by
  have none : (l:ℝ) - h = 0 → mark (l=j) = mark (h=j) := by
    intro hl
    have q : l = h := by exact_mod_cast sub_eq_zero.mp hl
    rw [q]
  have up : (l:ℝ) - h = 1 → mark (l=j) = mark (h+1=j) := by
    intro hl
    have q : (l:ℝ) = h+1 := by linarith
    have q' : l = h+1 := by exact_mod_cast q
    rw [q']
  have down : (l:ℝ) - h = -1 → mark (l=j) = mark (j+1=h) := by
    intro hl
    have q : (l:ℝ) + 1 = h := by linarith
    have q' : l+1 = h := by exact_mod_cast q
    rw [show (l=j) = (j+1=h) from propext (by omega)]
  rcases hk with rfl | ⟨rfl,rfl,rfl⟩
  · rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;>
      norm_num at hstep ⊢ <;> first | exact up hstep | exact down hstep | exact none hstep
  · norm_num at hstep ⊢
    exact none hstep

theorem mark_bit (P : Prop) : mark P = 0 ∨ mark P = 1 := by
  by_cases a : P <;> simp [a]

theorem shuffle_observe (r : Rank n) (j : Level n) {i u v : Fin n}
    (hu : u ∈ unseen i) (hv : v ∈ unseen i) :
    mark (ht (shuffle i u v r) (i.val+1) = j) =
      D r i u * D r.symm i v * mark (j.val+1=(ht r i.val).val)
      + ((1-D r i u)*(1-D r.symm i v)-mark (r u=v)) * mark ((ht r i.val).val+1=j.val)
      + (D r i u*(1-D r.symm i v)+(1-D r i u)*D r.symm i v+mark (r u=v)) *
        mark ((ht r i.val).val=j.val) := by
  rw [Fin.ext_iff]
  apply observe (mark_bit _) (mark_bit _) _ (shuffle_delta r hu hv)
  by_cases m : r u = v
  · right
    refine ⟨mark_yes m,mark_no (m.symm ▸ not_lt.mpr (mem_unseen.mp hv)),?_⟩
    rw [← m, r.symm_apply_apply]
    exact mark_no (not_lt.mpr (mem_unseen.mp hu))
  · exact Or.inl (mark_no m)

theorem shuffle_count (i : Fin n) (r : Rank n) (j : Level n) :
    ∑ u ∈ unseen i, ∑ v ∈ unseen i, mark (ht (shuffle i u v r) (i.val+1) = j) =
      mult (n-i.val) (ht r i.val) j := by
  have e := sum_congr (s₁ := unseen i) (s₂ := unseen i) rfl
    (fun u hu => sum_congr rfl (fun v hv => shuffle_observe r j hu hv))
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_one, card_unseen, D_sum, ht_symm, hit_sum, mult]
  ring

def Early (t : ℕ) (W : Rank n → ℝ) : Prop :=
  ∀ r s, (∀ b ≤ t, ht r b = ht s b) → W r = W s

theorem weighted_count (i : Fin n) (j : Level n) {W : Rank n → ℝ} (hW : Early i.val W) :
    ((n-i.val:ℕ):ℝ)^2 * (∑ r, W r * mark (ht r (i.val+1) = j)) =
      ∑ r, W r * mult (n-i.val) (ht r i.val) j := by
  simp only [← shuffle_count, mul_sum]
  rw [sum_comm (f := fun r u => ∑ v ∈ unseen i, W r * mark (ht (shuffle i u v r) (i.val+1) = j))]
  have hv : ∀ u ∈ unseen i, ∀ v ∈ unseen i,
      ∑ r, W r * mark (ht (shuffle i u v r) (i.val+1) = j) =
      ∑ r, W r * mark (ht r (i.val+1) = j) := by
    intro u hu v hv
    apply Fintype.sum_bijective _ (inv_shuffle i u v).bijective
    intro r
    rw [hW r (shuffle i u v r) (fun b hb => (ht_shuffle r hu hv hb).symm)]
  conv_rhs =>
    arg 2; ext u
    rw [sum_comm]
  rw [← mul_sum]
  have g : ∀ u ∈ unseen i,
      (∑ v ∈ unseen i, ∑ r, W r * mark (ht (shuffle i u v r) (i.val+1) = j)) =
      ∑ _ ∈ unseen i, ∑ r, W r * mark (ht r (i.val+1) = j) :=
    fun u hu => sum_congr rfl (hv u hu)
  rw [sum_congr rfl g]
  simp only [sum_const, card_unseen, nsmul_eq_mul]
  ring

end
end PM
