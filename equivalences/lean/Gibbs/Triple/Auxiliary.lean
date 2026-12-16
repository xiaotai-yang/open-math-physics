import Gibbs.Triple.Upper

/-! # A compressed expectation gives an operator norm on a product range -/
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

lemma auxiliary {R : Op μ} (p : Projection P) (q : Projection Q) (h : Projection A)
    (m : Commute A Q) (v : Q*P*Q = R*Q)
    (t : ‖R-B‖ ≤ ε) (u : ‖A*B*A‖ ≤ c) (g : 0 ≤ δ) (k : ε+c ≤ δ^2) :
    ‖P*(A*Q)‖ ≤ δ := by
  have b : ‖A*R*A‖ ≤ ε+c := by
    apply (norm_le_norm_sub_add _ (A*B*A)).trans
    rw [←Matrix.sub_mul,←Matrix.mul_sub]
    exact add_le_add ((clip_norm h _).trans t) u
  have e : (P*(A*Q))ᴴ * (P*(A*Q)) = A*R*A*Q := by
    rw [conjTranspose_mul,conjTranspose_mul,h.herm.eq,q.herm.eq,p.herm.eq,
      Matrix.mul_assoc,←Matrix.mul_assoc P,p.sq]
    calc
      _ = (A*Q)*P*(Q*A) := by rw [m.eq]; simp only [Matrix.mul_assoc]
      _ = A * (Q*P*Q) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [v,←Matrix.mul_assoc A R,Matrix.mul_assoc _ Q,←m.eq]; simp only [Matrix.mul_assoc]
  apply le_of_sq_le_sq _ g
  rw [sq,←l2_opNorm_conjTranspose_mul_self,e]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) q.bound).trans
    (b.trans k))

end Gibbs.Triple
