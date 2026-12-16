import Gibbs.Upgrade.Regions

/-! # One error budget for the exterior, the removed centers and the local observable -/
noncomputable section
open Real Finset Matrix Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Upgrade
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Interior
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {ρ σ : State μ} {A B : Op μ} {Y : Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b c C D L T δ ε η : ℝ}
  {d R r s n m α : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}
  {i : I ⊆ Z.sites}

def Covers (Λ I : Region d) (r : ℕ) (T L b D a C c ε : ℝ) : Prop :=
  T*((patch Λ I r).card * (C*exp (-c*r))) ≤ ε ∧
  L*I.card*exp (-b*r) ≤ ε ∧ Shell.fee T L b D a Λ I r ≤ ε

def price (T L D C : ℝ) := T*C + 2*(L + 4*T*D)

lemma site_loss (p : W ⊆ S) (e : η ≤ c) (r : ℕ) :
    (W.card:ℝ)*exp (-c*r) ≤ (1+S.card)*exp (-η*r) := by
  exact mul_le_mul
    ((Nat.cast_le.mpr (card_le_card p)).trans (le_add_of_nonneg_left zero_le_one))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg e) (Nat.cast_nonneg _)))
    (exp_nonneg _) (by positivity)

lemma covers (i : I ⊆ Λ) (r : ℕ) (t : 0 < T) (l : 0 < L) (u : 0 < D) (j : 0 < C)
    (ea : η ≤ a) (eb : η ≤ b) (ec : η ≤ c) :
    Covers Λ I r T L b D a C c
      (price T L D C*(1+(patch Λ I r).card)*exp (-η*r)) := by
  let w := (1+(patch Λ I r).card:ℝ)*exp (-η*r)
  have x : 0 ≤ w := by unfold w; positivity
  have m : (I.card:ℝ)*exp (-b*r) ≤ w :=
    site_loss ((sub_hood i).trans core) eb _
  have f : ((hood Λ I r).card:ℝ)*exp (-a*r) ≤ w := site_loss core ea _
  have g : ((patch Λ I r).card:ℝ)*exp (-c*r) ≤ w :=
    site_loss (Subset.refl _) ec _
  have k := mul_le_mul_of_nonneg_left m l.le
  have o := mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 4*T*D)
  have y := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ T*C)
  have z : 0 ≤ T*C*w := by positivity
  have v : 0 ≤ L*w := by positivity
  have h : 0 ≤ 4*T*D*w := by positivity
  unfold Covers
  rw [mul_assoc (price _ _ _ _)]
  change _ ≤ price T L D C * w ∧ _ ≤ price T L D C * w ∧ _ ≤ price T L D C * w
  unfold price Shell.fee
  exact ⟨by linarith only [y,h,v],by linarith only [k,h,z,v],by linarith only [k,o,z]⟩

end Gibbs.Upgrade
