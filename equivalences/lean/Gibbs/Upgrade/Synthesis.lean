import Gibbs.Upgrade.Costs

/-! # All inputs to the energy argument on the original volume -/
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

def Isolated (F : Family d) (δ : ℝ) :=
  ∀ α : ℕ, ∀ᶠ m : ℕ in atTop, ∀ Z ∈ F, Protected Z α m δ

lemma trial (o : Isolated F δ) (y : 0 < δ) (x : Z ∈ F)
    (g : Protected Z (α+4) m δ) (t : Shell.Truncates Z (time δ) L b)
    (l : ∀ S, Parent.Localized Z S D a) (u : Changed.SmallEnergy F R C c)
    (j : R ≤ m^2) (w : Covers Z.sites I (m^2) (time δ) L b D a C c ε)
    (i : I ⊆ Z.sites) (h : I.Nonempty) (z : Small I (α*m^2))
    (E : Exterior Z.sites (hood Z.sites I (8*m^2)))
    (O : Op (Block Z)) (p : O.IsHermitian) (f : Local (Layout.data d) i O)
    (q : ‖O‖ ≤ 2) (v : (reference Z).mean O = 0) :
    Trial (Shell.real Z) (Parent.region Z.energy (patch Z.sites I (m^2)))
      (reference Z) (Changed.altered Z E)
      ((Layout.data d).incl (hood_sub : zone Z.sites I (m^2) ⊆ Z.sites)) O δ ε := by
  have r := (time_pos y).le
  refine ⟨(Parent.region_psd _ _).isHermitian,p,q,v,y,?_,Changed.fixed Z _,
    fun B k => global_bound o x y k,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (u Z x hood_sub E _ (cover j)) r).trans w.1
  · exact controls g hood_sub (h.mono (sub_hood i)) (small_zone z _)
  · intro n
    exact (t i h O f q hood_sub _ core n).trans
      (mul_le_mul_of_nonneg_left w.2.1 (by positivity))
  intro n
  obtain ⟨Y,b',k⟩ := t.approx r l i h O p f q (m^2) n
  exact ⟨Y,b',k.trans (mul_le_mul_of_nonneg_left w.2.2 (by positivity))⟩

end Gibbs.Upgrade
