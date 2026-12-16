import Gibbs.Triple.Locations

/-! # Vacuum compression on an entire neighborhood acts as expectation there -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Triple
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {A B P Q : Op μ} {X Y U V : Op (μ × κ)}
  {τ : State κ} {σ ρ : State μ}
variable {d s r t n m R : ℕ} {D G : Layout d} {Λ I S T W : Region d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {z : Site d} {w : Vacuum (D.pair G)}
  {C J a b c δ ε K γ θ : ℝ}
variable {W₀ U₀ X₀ : Op (D.V Λ × G.V Λ)} {A₀ B₀ : Op (D.V Λ)}
  {η : State (G.V Λ)} {ω : State (D.V Λ)}

lemma collapse (v : Vacuum D) {A : Op (D.V Λ)} (a : Local D i A) :
    pass v Λ I * A * pass v Λ I = (v.state Λ).mean A • pass v Λ I := by
  obtain ⟨X,rfl⟩ := a
  have m := same_tests (v.read i) X
  rw [State.onAlgebra_mean] at m
  rw [pass_at v i,successOn,←map_mul,←map_mul,(v.pure _).collapse,map_smul,m]

lemma reset_add (g : Op ι →⋆ₐ[ℂ] Op μ) (ρ : State ι) (A B : Op μ) :
    reset g ρ (A+B) = reset g ρ A + reset g ρ B := by
  simp only [reset,Matrix.mul_add,Matrix.add_mul,sum_add_distrib]

lemma compress (v : Vacuum D) {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} (a : Placed D f i A) :
    f (pass v Λ I)*A*f (pass v Λ I) = reset f (v.state Λ) A * f (pass v Λ I) ∧
      Fixed f (reset f (v.state Λ) A) := by
  induction a with
  | @term X B k b =>
    rw [reset_product _ _ X b]
    refine ⟨?_,fun Y => (b Y).smul_left _⟩
    have c := congrArg f (collapse v k)
    simp only [map_mul,map_smul] at c
    rw [←Matrix.mul_assoc,Matrix.mul_assoc _ B,(b _).eq,←Matrix.mul_assoc,c,
      Matrix.smul_mul,Matrix.smul_mul,(b _).eq]
  | add _ _ k h =>
    rw [Matrix.mul_add,Matrix.add_mul,k.1,h.1,reset_add,Matrix.add_mul]
    exact ⟨rfl,fun Y => (k.2 Y).add_left (h.2 Y)⟩

end Gibbs.Triple
