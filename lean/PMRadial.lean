import PMTransfer

namespace PM
noncomputable section
open Finset
open scoped Classical

variable {n : ℕ}
/-- Cardinality factor for F unseen rows and h outstanding matches. -/
def C (F h : ℕ) : ℝ := (F.factorial : ℝ) * (F.choose h : ℝ)

/-- Counts of unseen row-column pairs, not transition probabilities. -/
def mult (F : ℕ) (h j : Level n) : ℝ :=
  h.val * (h.val : ℝ) * mark (j.val + 1 = h.val)
  + ((F : ℝ) - h.val) * ((F : ℝ) - h.val - 1) * mark (h.val + 1 = j.val)
  + ((F : ℝ) - h.val) * (2 * (h.val : ℝ) + 1) * mark (h.val = j.val)

theorem C_step (F h : ℕ) :
    C (F+1) h * ((F:ℝ) + 1 - h) = ((F:ℝ)+1)^2 * C F h := by
  by_cases e : h ≤ F+1
  · have q : (F.choose h:ℝ) * (F+1) = ((F+1).choose h:ℝ) * ((F:ℝ)+1-h) := by
      have q' := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_mul_succ_eq F h)
      simpa only [Nat.cast_mul, Nat.cast_sub e, Nat.cast_add, Nat.cast_one] using q'
    simp only [C,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linarith only [congrArg (fun t : ℝ => t * ((F:ℝ)+1) * F.factorial) q]
  · simp [C,Nat.choose_eq_zero_of_lt (show F+1 < h by omega),
      Nat.choose_eq_zero_of_lt (show F < h by omega)]

theorem C_next (F h : ℕ) :
    C F (h+1) * ((h:ℝ)+1) = C F h * ((F:ℝ)-h) := by
  by_cases e : h ≤ F
  · have q : (F.choose (h+1):ℝ) * (h+1) = (F.choose h:ℝ) * ((F:ℝ)-h) := by
      have q' := congrArg (fun t : ℕ => (t:ℝ)) (Nat.choose_succ_right_eq F h)
      simpa only [Nat.cast_mul, Nat.cast_sub e, Nat.cast_add, Nat.cast_one] using q'
    simp only [C, mul_assoc, q]
  · simp [C,Nat.choose_eq_zero_of_lt (show F < h+1 by omega),
      Nat.choose_eq_zero_of_lt (show F < h by omega)]

theorem C_balance {F : ℕ} (hp : 0 < F) (h j : Level n) :
    C F h.val * mult F h j = (F : ℝ)^2 * T h j * C (F-1) j.val := by
  cases F with
  | zero => omega
  | succ F =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, T,mult]
    by_cases a : h.val = j.val
    · have p : h.val + 1 ≠ j.val := by omega
      have q : j.val + 1 ≠ h.val := by omega
      rw [if_pos a, mark_yes a, mark_no p, mark_no q, a]
      linarith only [congrArg (fun t : ℝ => t * (2*(j.val:ℝ)+1)) (C_step F j.val)]
    rw [if_neg a,mark_no a]
    by_cases b : h.val + 1 = j.val
    · have q : j.val + 1 ≠ h.val := by omega
      rw [if_pos b,mark_yes b,mark_no q,← b,Nat.cast_succ]
      linarith only [congrArg (fun t : ℝ => t * ((F:ℝ) - h.val)) (C_step F h.val),
        congrArg (fun t : ℝ => t * ((F:ℝ)+1)^2) (C_next F h.val)]
    rw [if_neg b,mark_no b]
    by_cases c : j.val + 1 = h.val
    · rw [if_pos c,mark_yes c,← c,Nat.cast_succ]
      have v := C_next (F+1) j.val
      rw [Nat.cast_add,Nat.cast_one] at v
      linarith only [congrArg (fun t : ℝ => t * ((j.val:ℝ)+1)) (C_step F j.val),
        congrArg (fun t : ℝ => t * ((j.val:ℝ)+1)) v]
    rw [if_neg c,mark_no c]; ring

end
end PM
