import Gibbs.FirstOrder.Joint

/-! # All constants fixed before the sample or memory is chosen -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}

structure Setup (F : Family d) (p q : ℕ) where
  radius : ℝ
  mesh : ℝ
  bins : Binning.Bins radius mesh
  cutoff : ℝ
  C : ℝ
  K : ℝ
  u : ℝ
  b : ℝ
  A : ℝ
  c : ℝ
  L : ℝ
  t_pos : 0 ≤ cutoff
  col : 0 < C
  log : 0 ≤ K
  spread : 0 < u
  coeff : 0 < b
  positive : 0 < A
  decay : 0 < c
  factor : 0 < L
  good : Contract.Good d q A c u
  controls : ∀ H ∈ F, ∃ M, Expense.Controls H M L A c
  works : LocalError.Works F bins cutoff q p C K
  generates : ∀ {H : Sample d}, H ∈ F → ∀ {G : Layout d} {w : Vacuum (plus G)}
    {U : Reduction.Joint H G} {τ : State (G.V H.sites)}, Reduction.Ready w U τ A c →
    Direction.Generates bins H (index d p q) (q+step d) b ∧ Generates bins H G τ p q b

theorem uniform (h : Qualitative F) (l : Regular F) (q : ℕ) (w : step d ≤ p+p) :
    Nonempty (Setup F p q) := by
  obtain ⟨L,A,c,m,k,t,g⟩ := Expense.uniform h l
  obtain ⟨T,K,_,z,e⟩ := LocalError.uniform l q w
  obtain ⟨u,v,j⟩ := Contract.constant d q k t
  obtain ⟨u₁,v₁,j₁⟩ := Contract.constant d (order d p q) k t
  obtain ⟨u₂,v₂,j₂⟩ := Contract.constant d (index d p q) k t
  obtain ⟨r,δ,b,B,n,y⟩ := Expansion.uniform h l k t (index d p q) (q+step d)
  obtain ⟨C,o,a⟩ := e B
  refine ⟨⟨r,δ,B,T,C,K,u,Direction.price d (index d p q) (q+step d) u₁ b u₂,A,c,L,
    Nat.cast_nonneg _,o,z,v,Direction.price_pos _ _ _ v₁ n v₂,k,t,m,j,g,a,?_⟩⟩
  intro H i G ω W τ f
  obtain ⟨M,d₀⟩ := (y i).2 f
  constructor
  · intro j Z a c k
    exact Direction.native f d₀ n j₁ j₂ c k
  intro j Z a c k
  exact Direction.joint f d₀ n j₁ j₂ c k

end Gibbs.FirstOrder
