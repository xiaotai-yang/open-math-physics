import Gibbs.Upgrade.Balance

/-! # An exponential bound on neighborhoods of radius eight times a square -/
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

def Squares (F : Family d) (α : ℕ) (C c : ℝ) :=
  ∀ᶠ m : ℕ in atTop, ∀ Z ∈ F, ∀ (I : Region d) (i : I ⊆ Z.sites), I.Nonempty →
    Small I (α*m^2) → InsensitiveAt Z I i (8*m^2) (C*exp (-c*(m^2:ℕ)))

theorem squares (q : Isolation F) (g : Regular F) (α : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ Squares F α C c := by
  obtain ⟨δ,y,w⟩ := q
  obtain ⟨L,b,l,z,t⟩ := Shell.tail g (time_pos y)
  obtain ⟨R,C,c,j,e,u⟩ := Changed.small_energy g
  obtain ⟨R',J,h⟩ := g
  obtain ⟨D,a,o,p,v⟩ := Parent.localization d R' h.nonneg
  obtain ⟨K,k,k₀,k₁,f⟩ := cost d α (time_pos y) l o j p z e
  refine ⟨132+26*K,k/2,by positivity,half_pos k₁,?_⟩
  unfold Squares
  filter_upwards [w (α+4),eventually_ge_atTop R] with m s r Z x I i a₀ a₁
  obtain ⟨n,n₀⟩ := balance k₀ k₁ (m^2)
  have a₂ : R ≤ m^2 := r.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  apply Tested.boundary
  intro E O o₁ o₂ o₃ o₄
  have z₀ := trial w y x (s Z x) (t Z x)
    (v Z (h.range Z x) (h.incident Z x)) u a₂ (f i a₀ _ a₁) i a₀ a₁ E O o₁ o₂ o₃ o₄
  exact (z₀.signal n).trans n₀

end Gibbs.Upgrade
