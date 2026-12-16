import Gibbs.Envelope.Sandwich

/-! # An arbitrary idle memory and a normalized column regularization -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

def noise (κ : Type) [Fintype κ] [DecidableEq κ] (ε : ℝ) : Op κ :=
  ((ε / Fintype.card κ:ℝ):ℂ) • (1 : Op κ)

lemma noise_pd [Nonempty κ] (a : 0 < ε) : (noise κ ε).PosDef :=
  posDef_smul_real PosDef.one (by positivity)

lemma noise_trace [Nonempty κ] (ε : ℝ) : mass (noise κ ε) = ε := by
  have l : 0 < (Fintype.card κ:ℝ) := by positivity
  rw [noise,mass_scale,mass,trace_one,Complex.natCast_re,div_mul_cancel₀ _ l.ne']

lemma embed_le (f : Op μ →⋆ₐ[ℂ] Op κ) (k : ∀ i, 0 ≤ w i) (C : ι → Op μ) :
    load (f ∘ C) w ≤ load C w :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (embed_norm f (C i)) _) (k i)

lemma embed_adjust {ν : Type} [Fintype ν] [DecidableEq ν] {A B : ι → Op ν}
    (f : Op ν →⋆ₐ[ℂ] Op μ) (g : Op ν →⋆ₐ[ℂ] Op κ) (k : ∀ i, 0 ≤ w i)
    (u : load A w ≤ 1/2) (v : load B w ≤ 1/2) (Y : Matrix μ κ ℂ) (p : 0 ≤ X) :
    ∃ G, Adjust (f ∘ A) (g ∘ B) w Y X G :=
  correction k ((embed_le f k _).trans u) ((embed_le g k _).trans v) Y p

end Gibbs.Envelope
