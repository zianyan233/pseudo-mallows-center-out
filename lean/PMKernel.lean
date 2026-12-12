import PMCounts

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

def Mass (t : ℕ) (W : Rank n → ℝ) (a : Level n → ℝ) : Prop :=
  ∀ j, ∑ r, W r * mark (ht r t = j) = a j * C (n-t) j.val

theorem Mass.test {t : ℕ} {W : Rank n → ℝ} {a : Level n → ℝ}
    (hm : Mass t W a) (f : Level n → ℝ) :
    ∑ r, W r * f (ht r t) = ∑ j, a j * C (n-t) j.val * f j := by
  unfold Mass at hm
  simp only [← hm,sum_mul]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun r => ?_
  simp only [mul_assoc, ← mul_sum, mark_sum_one']

def upd (z : ℝ) (t : ℕ) (W : Rank n → ℝ) (g : Level n → Level n → ℝ) (r : Rank n) :=
  W r * g (ht r t) (ht r (t+1)) * z^(ht r (t+1)).val

def move (z : ℝ) (a : Level n → ℝ) (g : Level n → Level n → ℝ) (j : Level n) :=
  (∑ h, a h * T h j * g h j) * z^j.val

theorem Early.upd' {t : ℕ} {W : Rank n → ℝ} (hw : Early t W) (z : ℝ)
    (g : Level n → Level n → ℝ) : Early (t+1) (upd z t W g) := by
  intro r s e
  unfold upd
  rw [hw r s (fun b hb => e b (by omega)), e t (by omega), e (t+1) (le_refl _)]

theorem Mass.upd' {i : Fin n} {W : Rank n → ℝ} {a : Level n → ℝ}
    (hw : Early i.val W) (hm : Mass i.val W a)
    (z : ℝ) (g : Level n → Level n → ℝ) :
    Mass (i.val+1) (upd z i.val W g) (move z a g) := by
  intro j
  have h : 0 < n-i.val := by omega
  have hw' : Early i.val (fun r => W r * g (ht r i.val) j) := by
    intro r s e
    dsimp only
    rw [hw r s e, e i.val (le_refl _)]
  have q := weighted_count i j hw'
  have e : (∑ r, upd z i.val W g r * mark (ht r (i.val+1)=j)) =
      (∑ r, W r * g (ht r i.val) j * mark (ht r (i.val+1)=j)) * z^j.val := by
    rw [sum_mul]
    refine Fintype.sum_congr _ _ fun r => ?_
    unfold upd
    by_cases p : ht r (i.val+1)=j
    · rw [p]; ring
    · rw [mark_no p]; ring
  rw [e]
  apply mul_left_cancel₀ (show ((n-i.val:ℕ):ℝ)^2 ≠ 0 from by positivity)
  rw [← mul_assoc, q]
  have mt := hm.test (fun b => g b j * mult (n-i.val) b j)
  conv_lhs =>
    lhs
    simp only [mul_assoc]
    rw [mt]
  unfold move
  rw [show n-(i.val+1) = n-i.val-1 by omega]
  simp only [sum_mul,mul_sum]
  refine Fintype.sum_congr _ _ fun l => ?_
  linarith only [congrArg (fun x : ℝ => x * a l * g l j * z^j.val) (C_balance h l j)]

theorem area_early (z : ℝ) (t : ℕ) :
    Early t (fun r : Rank n => area z r 0 t) := by
  intro r s e
  unfold area
  refine prod_congr rfl (fun k hk => ?_)
  rw [mem_range] at hk
  rw [e (0+k+1) (by omega)]

theorem area_upd (z : ℝ) (t : ℕ) (r : Rank n) :
    area z r 0 (t+1) = upd z t (fun x => area z x 0 t) (fun _ _ => 1) r := by
  simp [area,upd,prod_range_succ]

theorem walk_upd (z : ℝ) (t : ℕ) :
    walk n z (t+1) = move z (walk n z t) (fun _ _ => 1) := by
  funext j
  simp [walk,move]

theorem area_mass (z : ℝ) {t : ℕ} (h : t ≤ n) :
    Mass t (fun r : Rank n => area z r 0 t) (walk n z t) := by
  induction t with
  | zero =>
    intro j
    by_cases e : j = 0
    · subst j
      simp [area,walk,C,Rank,Fintype.card_perm]
    · simp [area,walk,e,Ne.symm e]
  | succ t ih =>
    rw [walk_upd, show (fun r : Rank n => area z r 0 (t+1)) =
       upd z t (fun r => area z r 0 t) (fun _ _ => 1) from funext (area_upd z t)]
    exact Mass.upd' (i := ⟨t,h⟩) (area_early z t) (ih (by omega)) z _

theorem area_left (z : ℝ) (t m : ℕ) (r : Rank n) :
    area z r t (m+1) = z^(ht r (t+1)).val * area z r (t+1) m := by
  unfold area
  rw [prod_range_succ',Nat.add_zero t,mul_comm]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [show t+(i+1)+1 = t+1+i+1 by omega]

theorem suffix {z : ℝ} (hz : 0 < z) {m t : ℕ} (h : t+m=n)
    {W : Rank n → ℝ} {a : Level n → ℝ} (hw : Early t W) (hm : Mass t W a) :
    ∑ r, W r * area z r t m = ∑ j, a j * walk n z m j / z^j.val := by
  induction m generalizing t W a with
  | zero =>
    simp only [Nat.add_zero] at h
    subst t
    have e := hm 0
    simp [area,walk,mark,mul_ite,ite_div,C] at e ⊢
    exact e
  | succ m ih =>
    let i : Fin n := ⟨t,by omega⟩
    have k := ih (t := t+1) (by omega) (hw.upd' z (fun _ _ => 1))
      (Mass.upd' (i := i) hw hm z (fun _ _ => 1))
    have e : (∑ r, W r * area z r t (m+1)) =
        ∑ r, upd z t W (fun _ _ => 1) r * area z r (t+1) m := by
      refine Fintype.sum_congr _ _ fun r => ?_
      rw [area_left]
      unfold upd; ring
    rw [e,k]
    simp only [move, walk, mul_one, sum_mul, mul_sum, div_eq_mul_inv]
    rw [sum_comm]
    refine Fintype.sum_congr _ _ fun l => Fintype.sum_congr _ _ fun j => ?_
    rw [T_symm j l]
    field_simp

end
end PM
