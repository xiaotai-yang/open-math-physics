import Gibbs.Reduction.Expansion

/-! # Finite row expansion on the prepared space with an arbitrarily small local remainder -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reduction
open Register Purity Alignment Double Remote Direct Sandwich CompactChange
open Rotation FinitePatch Binning

variable {d n m s k p : ℕ} {c C ε δ r b a z : ℝ} {F : Family d} {H : Sample d}
  {x y : Site d} {G : Layout d} {B : Bins r ε}
  {w : Vacuum (plus G)} {W : Op (Block H × G.V H.sites)} {T : State (G.V H.sites)}
  {L : H.sites → Axis → ℝ → Aug H G} {Z : Aug H G}
variable {O : Joint H G} {N : H.sites → Axis → ℝ → Joint H G}


structure Reduces (B : Bins r ε) (w : Vacuum (plus G)) (W : Joint H G)
    (T : State (G.V H.sites)) (x : Site d) (s p : ℕ) (b a : ℝ) (O : Joint H G)
    (N : H.sites → Axis → ℝ → Joint H G) : Prop where
  small : Tiny (plus G) x p a O
  kills : O * vacuum H w = 0
  localized : ∀ y ∈ window H x s, ∀ j u, Tiny (plus G) x p b (N y j u)
  acts : ∀ Y : Op (Block H), point H w x * input W T Y =
    (O + total B W x s N) * input W T Y

def Works (F : Family d) (B : Bins r ε) (C c : ℝ) (p s : ℕ) (b a : ℝ) :=
  ∀ {H : Sample d}, H ∈ F →
    (∀ y : H.sites, ∀ j u, Tiny (FinitePatch.base d) y.val p b (atSeed (last B u) H y j)) ∧
    ∀ {G : Layout d} {w : Vacuum (plus G)} {W : Joint H G}
      {T : State (G.V H.sites)}, Ready w W T C c →
      ∀ x ∈ H.sites, ∃ O N, Reduces B w W T x s p b a O N

theorem uniform (h : Qualitative F) (l : Regular F) (q : 0 < C) (j : 0 < c)
    (p : ℕ) (v : 0 < a) :
    ∃ (s : ℕ) (r ε b : ℝ) (B : Bins r ε), 0 < b ∧ Works F B C c p s b a := by
  obtain ⟨z,g,t⟩ := Contract.constant d p q j
  obtain ⟨s,r,ε,b,B,o,f⟩ := FinitePatch.uniform h l q j p (div_pos v g)
  refine ⟨s,r,ε,b+b*z,B,by positivity,?_⟩
  intro H i
  obtain ⟨k,e⟩ := f i
  refine ⟨fun y j u => Moment.mono (k y j u) (le_add_of_nonneg_right (by positivity)),?_⟩
  intro G w W T u x m
  obtain ⟨Z,L,r₀⟩ := e u x m
  exact ⟨_,_,Moment.mono (read_tiny u t r₀.small)
      (div_mul_cancel₀ a g.ne').le,read_zero u r₀.vacuum,fun y a j v =>
        Moment.mono (read_tiny u t (r₀.localCoeff y a j v)) (le_add_of_nonneg_left o.le),
    read_action u r₀⟩

end Gibbs.Reduction
