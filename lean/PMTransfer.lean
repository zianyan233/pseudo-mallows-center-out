import PMBasic

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}

/-- A sign condition on each pair of exchanged terms suffices. -/
theorem pair_nonneg {α : Type} [Fintype α] (f : α → α → ℝ)
    (hf : ∀ i j, 0 ≤ f i j + f j i) :
    0 ≤ ∑ i, ∑ j, f i j := by
  have h : 0 ≤ ∑ i, ∑ j, (f i j + f j i) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hf i j
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun i j => f j i)] at h
  linarith

def T (h j : Level n) : ℝ :=
  if h.val = j.val then 2 * (h.val : ℝ) + 1
  else if h.val + 1 = j.val then j.val
  else if j.val + 1 = h.val then h.val else 0

theorem T_symm (h j : Level n) : T h j = T j h := by
  by_cases ht : h = j
  · subst j; rfl
  have hv : h.val ≠ j.val := fun e => ht (Fin.ext e)
  unfold T
  split_ifs <;> first | omega | rfl

theorem T_nonneg (h j : Level n) : 0 ≤ T h j := by
  unfold T
  split_ifs <;> positivity

theorem T_band {h j : Level n} (hT : T h j ≠ 0) :
    h.val ≤ j.val+1 ∧ j.val ≤ h.val+1 := by
  unfold T at hT
  split_ifs at hT <;> first | omega | contradiction

theorem T_minor {i j a b : Level n} (hij : i ≤ j) (hab : a ≤ b) :
    T i b * T j a ≤ T i a * T j b := by
  rcases hij.eq_or_lt with e|hi
  · subst j; exact le_of_eq (mul_comm _ _)
  rcases hab.eq_or_lt with e|ha
  · subst b; exact le_rfl
  have nn := mul_nonneg (T_nonneg i a) (T_nonneg j b)
  by_cases p : T i b = 0
  · simpa [p] using nn
  by_cases q : T j a = 0
  · simpa [q] using nn
  have := T_band p
  have := T_band q
  change i.val < j.val at hi
  change a.val < b.val at ha
  have h1 : a = i := Fin.ext (by omega)
  have h2 : b = j := Fin.ext (by omega)
  subst a; subst b
  have e : j.val = i.val + 1 := by omega
  simp only [T, e, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  split_ifs <;> first | omega | nlinarith [(show 0 ≤ (i.val:ℝ) by positivity)]

def walk (n : ℕ) (z : ℝ) : ℕ → Level n → ℝ
  | 0, h => mark (h = 0)
  | m+1, j => (∑ h, walk n z m h * T h j) * z^j.val

theorem walk_nonneg {z : ℝ} (hz : 0 < z) (m : ℕ) (h : Level n) :
    0 ≤ walk n z m h := by
  induction m generalizing h with
  | zero => simp only [walk,mark]; split <;> norm_num
  | succ m ih =>
    rw [walk]
    exact mul_nonneg (sum_nonneg fun i _ => mul_nonneg (ih i) (T_nonneg i h)) (by positivity)

theorem walk_minor {z : ℝ} (hz : 0 < z) {L M : ℕ} (hm : L ≤ M)
    {a b : Level n} (hab : a ≤ b) :
    walk n z L b * walk n z M a ≤ walk n z L a * walk n z M b := by
  induction L generalizing M a b with
  | zero =>
    by_cases hb : b = 0
    · have ha : a = 0 := le_antisymm (hb ▸ hab) (Fin.zero_le a)
      rw [ha,hb]
    rw [walk,mark_no hb,zero_mul]
    exact mul_nonneg (walk_nonneg hz 0 a) (walk_nonneg hz M b)
  | succ L ih =>
    cases M with
    | zero => omega
    | succ M =>
      have k : L ≤ M := by omega
      have hp : 0 ≤ ∑ i : Level n, ∑ j : Level n,
          (walk n z L i * T i a * (walk n z M j * T j b)
           - walk n z L i * T i b * (walk n z M j * T j a)) := by
        apply pair_nonneg
        intro i j
        rcases le_total i j with h|h
        · have w := mul_nonneg (sub_nonneg.mpr (ih k h)) (sub_nonneg.mpr (T_minor h hab))
          linarith only [w]
        · have w := mul_nonneg (sub_nonneg.mpr (ih k h)) (sub_nonneg.mpr (T_minor h hab))
          linarith only [w]
      simp only [sum_sub_distrib, ← mul_sum, ← sum_mul] at hp
      simp only [walk]
      linarith only [mul_nonneg hp (show 0 ≤ z^a.val*z^b.val by positivity)]

end
end PM
