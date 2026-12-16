import Gibbs.Expansion.Apply

/-! # An exact finite list for every sample at any prescribed decay orders -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Expansion
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning Reduction
open Feedback Weight

variable {d n m s k p q t : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {O : H.sites → Joint H G} {N : H.sites → H.sites → Axis → ℝ → Joint H G}


structure Gives (B : Bins r ε) (w : Vacuum (plus G)) (W : Joint H G)
    (T : State (G.V H.sites)) (p q : ℕ) (b : ℝ) (M : ListCoeff H G) : Prop where
  coeff : ∀ j u, Control (plus G) H.sites p q b (M j u)
  identity : ∀ i : H.sites, ∀ Y : Op (Block H),
    point H w i.val * input W T Y = assemble B W M i * input W T Y

def Works (F : Family d) (B : Bins r ε) (C c : ℝ) (p q : ℕ) (b : ℝ) :=
  ∀ {H : Sample d}, H ∈ F →
    (∀ y : H.sites, ∀ j u, Tiny (FinitePatch.base d) y.val p b (atSeed (last B u) H y j)) ∧
    ∀ {G : Layout d} {w : Vacuum (plus G)} {W : Joint H G}
      {T : State (G.V H.sites)}, Ready w W T C c →
      ∃ M, Gives B w W T p q b M

/-- Select the list once, before choosing the system, preparation or input. -/
theorem uniform (h : Qualitative F) (l : Regular F) (i : 0 < C) (j : 0 < c)
    (p q : ℕ) : ∃ (r ε b : ℝ) (B : Bins r ε), 0 < b ∧ Works F B C c p q b := by
  obtain ⟨s,r,ε,b,B,v,e⟩ := Reduction.uniform h l i j (order d p q) (positive d p (need d p q))
  have z := loss_pos d p q s v
  refine ⟨r,ε,b+loss d p q s b,B,add_pos v z,?_⟩
  intro H m
  obtain ⟨t,f⟩ := e m
  refine ⟨fun y j u => Moment.mono (Moment.lower (t y j u) (Nat.le_add_right _ _))
    (le_add_of_nonneg_right z.le),?_⟩
  intro G w W T g
  choose O N h using fun i : H.sites => f g i.val i.property
  obtain ⟨M,k,y⟩ := remove h v
  exact ⟨M,fun j u => Feedback.mono (k j u) (le_add_of_nonneg_left v.le),y⟩

end Gibbs.Expansion
