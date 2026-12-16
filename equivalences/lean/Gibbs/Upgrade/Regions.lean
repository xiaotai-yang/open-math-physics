import Gibbs.Upgrade.Observation

/-! # Three nested neighborhoods and one volume estimate -/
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

def zone (Λ I : Region d) (r : ℕ) := hood Λ I (2*r)

def patch (Λ I : Region d) (r : ℕ) := hood Λ (zone Λ I r) (4*r)

lemma core : hood Λ I r ⊆ patch Λ I r :=
  (hood_mono (by omega : r ≤ 2*r)).trans (sub_hood hood_sub)

lemma cover (h : R ≤ r) : hood Λ (patch Λ I r) (r+R) ⊆ hood Λ I (8*r) :=
  (double_hood (by omega : 4*r+(r+R) ≤ 6*r)).trans
    (double_hood (by omega : 2*r+6*r ≤ 8*r))

lemma small_zone (l : Small I (α*r)) (Λ : Region d) :
    Small (zone Λ I r) ((α+4)*r) := by
  rw [show (α+4)*r = 2*r+α*r+2*r by ring]
  exact small_hood l Λ _

lemma patch_card (h : I.Nonempty) (l : Small I (α*r)) (i : I ⊆ Λ) :
    (patch Λ I r).card ≤ (2*((α+12)*r)+1)^d := by
  have g := small_hood (small_zone l Λ) Λ (4*r)
  rw [show 4*r + (α+4)*r + 4*r = (α+12)*r by ring] at g
  exact small_card g (h.mono ((sub_hood i).trans core))

end Gibbs.Upgrade
