import Gibbs.Grid.Band
import Gibbs.Patch.Boundary

/-! # Each filled box consumes only the available part of its collar -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Grid
variable {d z M R r s a k : ℕ} {Λ I S Q T U P A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {p q : Site d} {ρ σ : State (Block H)}

structure Gate (H : Sample d) (z r : ℕ) (X : Region d) (p : Site d) (ε : ℝ) where
  U : Op (Two H)
  acts : Fills H (H.sites \ wide H.sites z p) (box H.sites z p) (missing H.sites z X p) U
  ok : Accurate (applyGate (reference H) acts.unit (reference H)) (reference H)
    (area_sub : area H.sites z r X p ⊆ H.sites) ε

lemma exists_gate (u : Patches F a s ε) (v : H ∈ F) (h : 40*s ≤ z)
    (j : 6*z ≤ a*s) : Nonempty (Gate H z (40*s) X p ε) := by
  have y : Small (H.sites \ (H.sites \ wide H.sites z p)) (a*s) := by
    rw [sdiff_sdiff_eq_self wide_sub]
    exact fun _ b _ c => (wide_small _ b _ c).mono j
  obtain ⟨U,m,k⟩ := u H v
    (area_sub : area H.sites z (40*s) X p ⊆ H.sites) spare y (box_away h) band_away
  exact ⟨U,m,k⟩

def Gate.send (g : Gate H z r X p ε) (ρ : State (Block H)) :=
  applyGate (reference H) g.acts.unit ρ

lemma Gate.certify (g : Gate H z r X p ε) (t : Tracks H.sites z r X P Y)
    (i : p ∈ P) (y : Y ⊆ H.sites)
    (k : Accurate ρ (reference H) (before_sub y : before H.sites z X p Y ⊆ H.sites) δ) :
    Accurate (g.send ρ) (reference H) y (δ+ε) := by
  obtain ⟨a,b⟩ := t.output i y
  exact transfer g.acts sdiff_subset (box_sub.trans wide_sub) missing_sub b
    before_cover a k (Within.refl _) g.ok

lemma Gate.untouched (g : Gate H z r X p ε) (y : Y ⊆ H.sites)
    (h : Disjoint Y (wide H.sites z p)) (ρ : State (Block H)) :
    Accurate (g.send ρ) ρ y 0 := by
  have i : Y ⊆ H.sites \ wide H.sites z p :=
    fun x l => mem_sdiff.mpr ⟨y l,disjoint_left.mp h l⟩
  apply within_of
  intro Z
  have e := nested_fixed i sdiff_subset (g.acts.fixed _) (leftOp _ _ Z)
  rw [first_in,oneSite,StarAlgHom.comp_apply] at e
  have a : g.Uᴴ * g.U = 1 := g.acts.unit.1
  rw [State.onAlgebra_mean,State.onAlgebra_mean,Gate.send,applyGate,State.onAlgebra_mean,
    state_mean,Matrix.mul_assoc,← e.eq,← Matrix.mul_assoc,a,one_mul,left_test,
    State.prod_mean,State.mean_one,mul_one]

end Grid
end Gibbs
