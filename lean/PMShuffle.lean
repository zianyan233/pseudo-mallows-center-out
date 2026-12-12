import PMHeight
import PMRadial

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}
def unseen (i : Fin n) := univ.filter fun u : Fin n => i.val ≤ u.val

@[simp] theorem mem_unseen {i u : Fin n} : u ∈ unseen i ↔ i.val ≤ u.val := by
  simp [unseen]

@[simp] theorem card_unseen (i : Fin n) : (unseen i).card = n-i.val := by
  suffices ((unseen i).card : ℝ) = ((n-i.val : ℕ) : ℝ) by exact_mod_cast this
  have er : (range n).filter (fun j => i.val ≤ j) = Ico i.val n := by
    ext j; simp [and_comm]
  unfold unseen
  rw [← sum_mark, Fin.sum_univ_eq_sum_range (fun j => mark (i.val ≤ j)) n, sum_mark, er, Nat.card_Ico]

def shuffle (i u v : Fin n) (r : Rank n) : Rank n :=
  Equiv.swap i v * r * Equiv.swap i u

theorem inv_shuffle (i u v : Fin n) : Function.Involutive (shuffle i u v) := by
  intro r
  unfold shuffle
  rw [← mul_assoc, ← mul_assoc, Equiv.swap_mul_self,one_mul,mul_assoc,
    Equiv.swap_mul_self,mul_one]

theorem swap_below {t : ℕ} {i u : Fin n} (hi : t ≤ i.val) (hu : t ≤ u.val) (x : Fin n) :
    ((Equiv.swap i u) x).val < t ↔ x.val < t := by
  by_cases a : x = i
  · subst x; rw [Equiv.swap_apply_left]; omega
  by_cases b : x = u
  · subst x; rw [Equiv.swap_apply_right]; omega
  rw [Equiv.swap_apply_of_ne_of_ne a b]

theorem ht_shuffle (r : Rank n) {i u v : Fin n} (hu : u ∈ unseen i) (hv : v ∈ unseen i)
    {t : ℕ} (ht' : t ≤ i.val) : ht (shuffle i u v r) t = ht r t := by
  have uu := ht'.trans (mem_unseen.mp hu)
  have vv := ht'.trans (mem_unseen.mp hv)
  unfold ht
  congr 2
  ext x
  simp only [mem_filter,mem_univ,true_and]
  by_cases h : x.val < t
  · have p : x ≠ i := by intro e; subst x; omega
    have q : x ≠ u := by intro e; subst x; omega
    simp only [shuffle, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne p q]
    have := swap_below ht' vv (r x)
    omega
  · simp [h]

def D (r : Rank n) (i u : Fin n) := mark ((r u).val < i.val)

theorem D_sum (r : Rank n) (i : Fin n) :
    ∑ u ∈ unseen i, D r i u = ((ht r i.val).val:ℝ) := by
  rw [← ht_symm r,ht_sum, ← Equiv.sum_comp r (fun a => mark (a.val < i.val ∧ i.val ≤ (r.symm a).val))]
  unfold unseen D
  rw [sum_filter]
  refine Fintype.sum_congr _ _ fun u => ?_
  rw [r.symm_apply_apply]
  by_cases hu : i.val ≤ u.val <;> simp [hu]

theorem hit_sum (r : Rank n) (i : Fin n) :
    ∑ u ∈ unseen i, ∑ v ∈ unseen i, mark (r u = v) =
      ((n-i.val : ℕ):ℝ) - (ht r i.val).val := by
  rw [← D_sum, ← card_unseen]
  have e : ((unseen i).card:ℝ) = ∑ _ ∈ unseen i, (1:ℝ) := by simp
  rw [e,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : i.val ≤ (r u).val
  · rw [sum_eq_single (r u)]
    · simp [D,mark,not_lt.mpr h]
    · exact fun v _ hv => mark_no (Ne.symm hv)
    · exact fun h' => False.elim (h' (mem_unseen.mpr h))
  · rw [sum_eq_zero]
    · simp [D,mark, lt_of_not_ge h]
    · intro v hv
      apply mark_no
      intro hv'
      exact h (hv' ▸ mem_unseen.mp hv)

theorem shuffle_delta (r : Rank n) {i u v : Fin n} (hu : u ∈ unseen i) (hv : v ∈ unseen i) :
    ((ht (shuffle i u v r) (i.val+1)).val : ℝ) - (ht r i.val).val =
      1 - D r i u - D r.symm i v - mark (r u = v) := by
  rw [← ht_shuffle r hu hv (le_refl i.val),ht_step]
  have e : (shuffle i u v r).symm i = Equiv.swap i u (r.symm v) := by
    apply (shuffle i u v r).injective
    rw [Equiv.apply_symm_apply]
    simp [shuffle]
  rw [e,swap_below (le_refl i.val) (mem_unseen.mp hu)]
  have s : shuffle i u v r i = Equiv.swap i v (r u) := by simp [shuffle]
  rw [s]
  have a := swap_below (le_refl i.val) (mem_unseen.mp hv) (r u)
  have b : ((Equiv.swap i v) (r u)).val = i.val ↔ r u = v := by
    rw [← Fin.ext_iff,Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
  simp only [D,mark]
  split_ifs <;> first | omega | norm_num

end
end PM
