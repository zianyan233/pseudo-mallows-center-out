import PMEmpirical

namespace PM
noncomputable section
open Finset
open scoped Classical

open Filter Topology
variable {n : ℕ}

/-- Full-ranking Mallows law at the actual true consensus c, arbitrary labels. -/
def Mallows (β : ℝ) (c r : Rank n) :=
  Real.exp (-β * cost r c) / total n β

theorem Mallows_sum (β : ℝ) (c : Rank n) : ∑ r, Mallows β c r = 1 := by
  simp only [Mallows,div_eq_mul_inv,← sum_mul,total_center]
  exact mul_inv_cancel₀ (total_pos n β).ne'

def TypicalAt (β : ℝ) (c : Rank n) (R : ℕ → Rank n) : Prop :=
  ∀ r, Tendsto (fun N => freq R N r) atTop (𝓝 (Mallows β c r))

/-- Visit items in order of nondecreasing distance of their true rank
from the midpoint, allowing either tie order. -/
def VAt (c o : Rank n) := VOrder (c * o)

def relabel (c : Rank n) (X : Score n) : Score n := fun i j => X (c⁻¹ i) j
def centered (c : Rank n) (R : ℕ → Rank n) (t : ℕ) : Rank n := R t * c⁻¹

theorem TypicalAt.center {β : ℝ} {c : Rank n} {R : ℕ → Rank n} (h : TypicalAt β c R) :
    Typical β (centered c R) := by
  intro r
  have e : ∀ N, freq (centered c R) N r = freq R N (r * c) := by
    intro N
    simp only [freq,centered,mul_inv_eq_iff_eq_mul]
  have q : cost (r*c) c = cost r 1 := by
    simp only [cost,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
    exact Equiv.sum_comp c (fun i => distF (r i) i)
  have t := h (r*c)
  simp only [Mallows,q] at t
  simpa only [e,wt] using t

theorem scores_relabel (β : ℝ) (c : Rank n) (R : ℕ → Rank n) (N : ℕ) :
    scores β (centered c R) N = relabel c (scores β R N) := rfl

theorem L_relabel (c : Rank n) (X : Score n) (s : Rank n) :
    L (relabel c X) (s*c⁻¹) = L X s :=
  Equiv.sum_comp c⁻¹ (fun i => X i (s i))

theorem Z_relabel (c : Rank n) (X : Score n) : Z (relabel c X) = Z X := by
  symm
  apply Fintype.sum_bijective _ (Equiv.mulRight c⁻¹).bijective
  intro s
  change Real.exp (-L X s) = Real.exp (-L (relabel c X) (s*c⁻¹))
  rw [L_relabel]

theorem proposal_relabel (c : Rank n) (X : Score n) (o s : Rank n) :
    proposal (relabel c X) (c * o) (s*c⁻¹) = proposal X o s := by
  simp [proposal,transP,denom,relabel]

theorem KL_relabel (c : Rank n) (X : Score n) (o : Rank n) :
    KL (relabel c X) (c * o) = KL X o := by
  symm
  apply Fintype.sum_bijective _ (Equiv.mulRight c⁻¹).bijective
  intro s
  have e : (Equiv.mulRight c⁻¹) s = s*c⁻¹ := rfl
  simp only [e,proposal_relabel,P,L_relabel,Z_relabel]

theorem ELBO_relabel (c : Rank n) (X : Score n) (o : Rank n) :
    ELBO (relabel c X) (c * o) = ELBO X o := by
  rw [elbo_identity,elbo_identity,Z_relabel,KL_relabel]

end
end PM
