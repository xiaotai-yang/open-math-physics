import Gibbs.Assembly.Gate
import Gibbs.Refinement.Preparation

/-! # Uniform paths from qualitative boundary insensitivity -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Assembly
open Alignment Purity CompactChange Double Layer Register Remote Recovery Refinement Stack Pairs SwapPath
variable {d n m k r s p q : ℕ} {H : Sample d} {K : Sample (d+1)}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Λ I J X : Region d} {Q S T U : Region (d+1)} {x y : Site d} {z : Site (d+1)}
  {i : I ⊆ Λ} {j : J ⊆ Λ} {D G : Layout d}
  {C c a b : ℝ} {P : Op μ → Prop} {A : Op μ} {F : Family d}
variable {R : Op μ} {t : ℝ} {B : Network H m} {u v : H.sites} {E : Finset H.sites}
  {L : Op (Block H)} {O : Op (D.V Λ)} {g : ℝ → Op (Block H)}
variable {Z : Op (Block H)} {A₀ : H.sites → Op (Block H)} {r₀ N : ℕ}
  {s₀ : ℝ} {V : Op (Block H × (Stack.spare d).V H.sites)} {τ : State ((Stack.spare d).V H.sites)}

lemma expand (h : Cascade.Cutoff d r n C c) (v : r ≤ N) :
    Cascade.Cutoff d N n C c :=
  ⟨h.big.trans v,fun _ k => h.bound _ (v.trans k)⟩

theorem gates (h : Qualitative F) (u : Regular F) (p q : ℕ) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ Idle.Gates F (d+1) p q a b b (π/2) := by
  obtain ⟨C,c,o,z,b⟩ := h.exact_preparation u
  obtain ⟨n,k⟩ := enough (d+1) p q
  obtain ⟨r,t⟩ := Cascade.cutoff d n o z
  let N := r+2*Stack.width d
  have j := expand t (show r ≤ N from Nat.le_add_right _ _)
  have y : 2*Stack.width d ≤ N := Nat.le_add_left _ _
  refine ⟨size d p q N n,factor N n,size_nonneg _ _ _ _ _,factor_nonneg _ _,?_⟩
  intro H m
  obtain ⟨V,e,g⟩ := b H m
  obtain ⟨τ,w,l⟩ := e.prepares
  have f : Direct.Frame (origin d) V (reference H) τ C c := ⟨e.unit,l,w,g,o⟩
  obtain ⟨Q,a,s⟩ := pad H
  exact ⟨slice d 0,metric d 0,Q,a,gate s f j y k⟩

theorem _root_.Gibbs.Qualitative.complete (h : Qualitative F) (u : Regular F) :
    CompleteMLSI F := by
  obtain ⟨a,b,x,y,k⟩ := gates h u (Weight.step (d+1)) (Weight.step (d+1))
  exact Idle.complete h u k (Nat.le_add_right _ _) le_rfl x y y (by positivity)

end Gibbs.Assembly
