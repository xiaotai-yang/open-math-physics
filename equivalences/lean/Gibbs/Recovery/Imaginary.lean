import Gibbs.Recovery.Gram

/-!
# Small imaginary part on the strip boundary

A nearby column on the buffered subsystem has a real pairing against
any Hermitian contraction. Test the two errors separately.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery

variable {ρ : State μ} {σ : State κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {L : Energy κ}
  {V : Op (κ × α)} {X Y : Col μ α}

namespace Reduction
variable (p : Reduction ρ f σ L)
include p

lemma local_edge (Z : Col κ α) (V : Op (κ × α)) :
    edge ρ f L V (fun i => f (Z i)) (fun i => f (Z i)) =
      trace (reduced (L.power (1/2)) Z * V) := by
  rw [reduced_expect (show (L.power (1/2)).IsHermitian from L.power_star _),edge]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [← embed_star,← map_mul,← map_mul,p.mean,State.mean,← p.log,Energy.slide,neg_neg]
  simp only [← Matrix.mul_assoc, Energy.power_mul, show (1:ℝ) + -(1/2) = 1/2 by norm_num]

lemma edge_real (h : V.IsHermitian) (k : Y ∈ Inside α f) :
    (edge ρ f L V Y Y).im = 0 := by
  obtain ⟨Z,_,a⟩ := k
  rw [funext a,p.local_edge]
  exact Complex.conj_eq_iff_im.mp (trace_real (reduced_pos _ _).isHermitian h)

variable [DecidableEq α]

lemma edge_bound (h : ‖V‖ ≤ 1) (pX : SmallCol X) {b : ℝ}
    (q : ∀ φ ∈ Tests α f, ‖φ X‖ ≤ b) : ‖edge ρ f L V X X‖ ≤ b := by
  rw [← norm_star]
  exact q _ (p.first_test h pX)

lemma edge_imag [Nonempty μ] (h : ‖V‖ ≤ 1) (v : V.IsHermitian)
    (pX : SmallCol X) (pY : Y ∈ Inside α f) {b : ℝ}
    (q : ∀ φ ∈ Tests α f, ‖φ (Y-X)‖ ≤ b) : |(edge ρ f L V X X).im| ≤ 2*b := by
  have a := q _ (p.first_test h pX)
  have k := q _ (p.second_test h pY)
  rw [map_sub] at a k
  change ‖star (edge ρ f L V Y X) - star (edge ρ f L V X X)‖ ≤ b at a
  change ‖edge ρ f L V Y Y - edge ρ f L V Y X‖ ≤ b at k
  rw [← star_sub, norm_star] at a
  have e := (Complex.abs_im_le_norm _).trans ((norm_sub_le_norm_sub_add_norm_sub
    (edge ρ f L V Y Y) (edge ρ f L V Y X) (edge ρ f L V X X)).trans (add_le_add k a))
  rw [Complex.sub_im,p.edge_real v pY,zero_sub,abs_neg,←two_mul] at e
  exact e

end Reduction
end Recovery
end Gibbs
