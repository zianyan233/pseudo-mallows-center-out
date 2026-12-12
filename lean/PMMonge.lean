import PMBasic

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

theorem dist_rev (i j : Fin n) : distF i.rev j.rev = distF i j := by
  have h1 : i.val+1 ≤ n := i.isLt
  have h2 : j.val+1 ≤ n := j.isLt
  simp only [distF,Fin.val_rev,Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_add,Nat.cast_one]
  rw [show (n:ℝ)-(i.val+1)-(n-(j.val+1)) = j.val - (i.val:ℝ) by ring, abs_sub_comm]

def reflect (r : Rank n) : Rank n := Fin.revPerm * r * Fin.revPerm
@[simp] theorem reflect_apply (r : Rank n) (i : Fin n) : reflect r i = (r i.rev).rev := rfl

theorem inv_reflect : Function.Involutive (reflect (n := n)) := by
  intro r; ext i
  simp

theorem wt_reflect (β : ℝ) (r : Rank n) : wt β (reflect r) = wt β r := by
  unfold wt cost
  rw [← Equiv.sum_comp Fin.revPerm (fun i => distF (reflect r i) ((1:Rank n) i))]
  have e : ∀ i : Fin n, Fin.revPerm i = i.rev := fun _ => rfl
  simp [e,dist_rev]

theorem gap_reflect (β : ℝ) (i j : Fin n) : gap β i.rev j.rev = gap β i j := by
  unfold gap
  symm
  apply Fintype.sum_bijective _ inv_reflect.bijective
  intro r; simp [wt_reflect,dist_rev]

theorem foot_monge {i j a b : Fin n} (h : i ≤ j) (g : a ≤ b) :
    distF i a + distF j b ≤ distF i b + distF j a := by
  have hl : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from h)
  have gl : (a.val:ℝ) ≤ b.val := by exact_mod_cast (show a.val ≤ b.val from g)
  simp only [distF,abs_eq_max_neg]
  repeat' first | rw [max_def] | split
  all_goals linarith

def switch (i j : Fin n) (r : Rank n) : Rank n := r * Equiv.swap i j

theorem inv_switch (i j : Fin n) : Function.Involutive (switch i j) := by
  intro r
  unfold switch
  rw [mul_assoc,Equiv.swap_mul_self,mul_one]

@[simp] theorem switch_l (i j : Fin n) (r : Rank n) : switch i j r i = r j := by
  simp [switch]
@[simp] theorem switch_r (i j : Fin n) (r : Rank n) : switch i j r j = r i := by
  simp [switch]

theorem switch_cost {i j : Fin n} (h : i < j) (r : Rank n) :
    cost (switch i j r) 1 - cost r 1 =
      distF (r j) i - distF (r i) i + (distF (r i) j - distF (r j) j) := by
  let d := fun x : Fin n => distF (switch i j r x) x - distF (r x) x
  have q : ∀ x, d x = (if x=i then d i else 0) + (if x=j then d j else 0) := by
    intro x
    by_cases a : x = i
    · subst x; simp [h.ne]
    by_cases b : x = j
    · subst x; simp [h.ne']
    simp [d,switch,a,b,Equiv.swap_apply_of_ne_of_ne a b]
  have e : ∑ x, d x = d i + d j := by
    calc
      _ = ∑ x, ((if x=i then d i else 0) + (if x=j then d j else 0)) := Fintype.sum_congr _ _ q
      _ = _ := by simp [sum_add_distrib]
  simpa only [cost, Equiv.Perm.one_apply, ← sum_sub_distrib,d,switch_l,switch_r] using e

theorem switch_wt {β : ℝ} (hb : 0 < β) {i j : Fin n} (h : i < j)
    (r : Rank n) (q : r i ≤ r j) : wt β (switch i j r) ≤ wt β r := by
  unfold wt
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonpos_left _ (by linarith)
  linarith only [switch_cost h r,foot_monge q h.le]

end
end PM
