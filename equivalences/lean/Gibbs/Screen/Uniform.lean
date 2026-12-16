import Gibbs.Screen.Scale

/-! # A common choice of parameters for ordinary clustering and recovery -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
def Parameters (d a b N R : ℕ) (J C c δ : ℝ) :=
  ∀ {Λ I : Region d} {D : Interaction d} {l : ℕ}, N ≤ l → I ⊆ Λ → I.Nonempty →
    Small I (a*l) → I.card ≤ a*l → Incident Λ D J →
    corr I (belt Λ I (b*l)) (b*l) C c ≤ δ ∧
    recoveryError d R J (cutMass Λ (hood Λ I (b*l)) D) (b*l) ≤ δ

theorem parameters (d a R : ℕ) (h : 0 ≤ J) (p : 0 < C) (q : 0 < c) (z : 0 < δ) :
    ∃ b N : ℕ, 0 < b ∧ 0 < N ∧ Parameters d a b N R J C c δ := by
  obtain ⟨b,N,k,f⟩ := scale d a p q z
  obtain ⟨D,w,u,v,m⟩ := recovery_decay d R h 3
  obtain ⟨L,l⟩ := exp_eventually_small u v z
  refine ⟨b,max N L + 1,k,Nat.succ_pos _,?_⟩
  intro Λ I G r e i n y t g
  obtain ⟨b₁,b₂⟩ := f (Λ := Λ) (by omega : N ≤ r) n y t
  refine ⟨b₂,?_⟩
  let s := b*r
  have x : Small (hood Λ I s) (3*s) :=
    small_fatten (a := 1) (t := 1) (by simpa using b₁) (by rw [one_mul])
  have j := small_card x (n.mono (sub_hood i))
  exact (m s s le_rfl _ j _ (cut_budget hood_sub g)).trans
    (l _ ((by omega : L ≤ r).trans (Nat.le_mul_of_pos_left _ k)))

end Gibbs.Screen
