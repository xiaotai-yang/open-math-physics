import Gibbs.LocalError.Levels

/-! # Uniform row bounds on every normalized rectangular amplitude -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalError
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {Y Z : Matrix μ κ ℂ} {M : Op μ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
open FilteredList Envelope
variable {X L : Op μ} {J' N : Op κ} {m : Op μ}

def Works (F : Family d) (B : Binning.Bins r δ) (T : ℝ) (q p : ℕ) (C K : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ (x : Site d)
    {μ κ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ} {Y : Matrix μ κ ℂ}
    {ε : ℝ} {b : Site d → ℝ},
    RealForm g → 0 < ε → (Y*Yᴴ).PosDef → Shape q b → Reads H f g Y q b →
    ∃ X N, Levels B T H f g Y x q p C K ε b X N

theorem uniform (h : Regular F) (q : ℕ) (w : step d ≤ p+p) :
    ∃ (n : ℕ) (K : ℝ), 1 ≤ n ∧ 0 ≤ K ∧
      ∀ {r δ : ℝ} (B : Binning.Bins r δ), ∃ C > 0, Works F B n q p C K := by
  obtain ⟨n,K,v,k,j⟩ := FilteredList.uniform h (show step d ≤ (q+p)+(q+p) by omega)
  refine ⟨n,K,v,k,?_⟩
  intro r δ B
  obtain ⟨C,c,m⟩ := MovingList.uniform h B (Nat.cast_nonneg n) q
  refine ⟨C,c,?_⟩
  intro H u x μ κ _ _ _ _ _ _ f g Y ε b t a l s z
  obtain ⟨X,N,x₁,x₂,y₁,y₂,e⟩ := j B u x f g t a l
  exact ⟨X,N,c.le,Nat.cast_nonneg n,w,s,z,l,x₁,x₂,y₁,y₂,e,z.moved t m u⟩

theorem Works.prepared [Nonempty μ] [Nonempty κ] (k : Works F B T q p C K)
    (i : H ∈ F) (x : Site d) (j : RealForm g)
    (a : 0 < ε) (h : unitVec (vec Y)) (l : (Y*Yᴴ).PosDef)
    {a₁ a₂ : ℝ} (t : Reduction.Ready w₀ U τ a₁ a₂)
    (b : Contract.Good d q a₁ a₂ u) (z : 0 ≤ u) :
    ∃ X N, Levels B T H f g Y x q p C K ε
      (bound w₀ (LocalError.prepared f g h t) q u) X N :=
  k i x j a l (shape _ _ _ z) (LocalError.amplitude h t b)

end Gibbs.LocalError
