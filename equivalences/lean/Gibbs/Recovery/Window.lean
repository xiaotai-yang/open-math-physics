import Gibbs.Recovery.Center

/-!
# The window estimate against a Hermitian contraction

The same test is used throughout. The first term in the estimate comes
from the short-time comparison and the second from analytic damping.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {τ : Type*} [Fintype τ] [DecidableEq τ]
namespace Spin
variable {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} (n : Spin τ j f)
  {t : ℝ} {X : Col μ α}

variable {n} [Nonempty μ] [Nonempty κ] [DecidableEq α]
  {σ : State κ} {D : Energy μ} {L : Energy κ}
  {w : τ → ℝ} {v s : ℝ}

def windowError (α : Type*) [Fintype α] (n : Spin τ j f) (w : τ → ℝ) (v s : ℝ) :=
  16*(n.net α).endCost w * Real.exp (v*s) +
    4*price (2*(n.net α).startCost + 1) s

theorem Represents.window (r : n.Represents D.mat)
    (p : Reduction D.gibbs f σ L)
    (h : X ∈ Inside α (f.comp j)) {Z : Col κ α} (z : IsometryCol Z)
    (x : ∀ i, X i = f (Z i)) (q : (n.net α).SpeedAt w v)
    (hs : 1 ≤ s) (small : 8*(n.net α).endCost w * Real.exp (v*s)*s ≤ 1)
    {V : Op (κ × α)} (a : V.IsHermitian) (k : ‖V‖ ≤ 1) :
    ‖trace (reduced (D.gibbs.eval Real.sqrt) X * levels α f V) -
      trace (reduced (L.power (1/2)) Z * V)‖ ≤ windowError α n w v s := by
  have hn := ((n.data α).cost (n.rules α)).nonneg
  have hj := ((n.data α).separates (n.rules α) q).price_nonneg
  unfold windowError
  apply center_estimate p D.faithful a k z x (by linarith) hs (by positivity)
  · intro t ht
    rw [gibbs_left]
    have h₁ := testTurn_norm k L t
    have h₂ := testTurn_hermitian a L t
    have h₃ := (inside_small h).turn (D.rotor_unit (-t))
    obtain ⟨u,Y,b,m⟩ := r.short h q small (show |-t| ≤ s by rwa [abs_neg])
    refine ⟨p.edge_bound h₁ h₃ u,(p.edge_imag h₁ h₂ h₃ b m).trans ?_⟩
    rw [abs_neg]
    exact le_of_eq (by ring)
  · intro t ht
    rw [gibbs_left]
    apply (p.edge_bound (testTurn_norm k L t) ((inside_small h).turn (D.rotor_unit (-t)))
      (r.long h (-t))).trans
    rw [abs_neg,add_mul,one_mul, Real.exp_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t|])
      (Real.exp_pos _).le

end Spin
end Recovery
end Gibbs
