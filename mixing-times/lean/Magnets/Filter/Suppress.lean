import Magnets.Filter.Tolerance

/-! # Exponential suppression of a prescribed cut in the sign basis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable [Nonempty Λ] {c : Cells Λ Q} {K ε : ℝ} {h R : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {s₀ t₀ : Bits Λ}

namespace Normal
variable (g : Normal D c h R V₀ K ε r M)

open Contour

def strength (d : ℕ) := 8*(1-log (Contour.tolerance d))

lemma strong (d : ℕ) : 8 ≤ strength d := by
  have v := log_nonpos (tolerance_pos d).le (tolerance_cost d).1
  unfold strength; linarith

include g

theorem cut_entropy (s : EvenLaw D.gibbs) (p : Accurate K ε M)
    (t : Tilt D.gibbs (c.gate (walls Q τ₀) K) z ω) :
    K * (walls Q τ₀).card ≤ 4 * ((walls Q τ₀).card - log z) := by
  let W := walls Q τ₀
  have k : c.gate W (-K) * c.gate W K = 1 := by simpa using c.gate_inv W (-K)
  have upper := t.cost k (c.contract W g.hot)
  have err := g.error p ω W
  have u := (g.error_upper (wall_sub (σ:=τ₀) (Λ:=Q)) g.hot ω).trans err
  have l := g.cost_lower (s.tilt t) (t.full D.faithful (c.gate_inv W K)) τ₀
  have nn : 0 ≤ load h ω (hood Q (zone Q W r) r) :=
    add_nonneg (by positivity) (avg_pos _ (g.local_pos hood_sub))
  have y := le_mul_of_one_le_right (rate_nn M g.small) (one_le_pow₀ (loss_one g.hot M) (n:=2))
  have e := (mul_le_mul_of_nonneg_right y nn).trans err
  have v := ω.entropy_nonneg _ D.faithful
  have f := satisfied_bound t
  unfold W at *
  linarith only [upper,u,e,l,v,f]

theorem suppress (s : EvenLaw D.gibbs) (p : Accurate K ε M) (u : strength d ≤ K) :
    CutSmall (prob D.gibbs) c.readout Q (Contour.tolerance d) := by
  intro τ₀
  let W := walls Q τ₀
  let z := normalizer D.gibbs c W K
  refine le_trans (wall_prob D.gibbs c W K) ?_
  have q := tolerance_pos d
  rcases le_or_gt z 0 with y|y
  · exact le_trans y (pow_nonneg q.le _)
  obtain ⟨ω,t⟩ := to_tilt y
  have r := g.cut_entropy s p t
  have k := mul_le_mul_of_nonneg_right u (Nat.cast_nonneg W.card : (0:ℝ) ≤ _)
  change z ≤ Contour.tolerance d ^ W.card
  rw [←log_le_log_iff y (by positivity),log_pow]
  have a := mul_nonpos_of_nonpos_of_nonneg (log_nonpos q.le (tolerance_cost d).1)
    (Nat.cast_nonneg W.card : (0:ℝ) ≤ _)
  unfold strength at k
  change K * W.card ≤ 4 * ((W.card:ℝ)-log z) at r
  linarith only [a,k,r,(Nat.cast_nonneg W.card : (0:ℝ) ≤ _)]

end Normal
end Chiral
end Magnets
