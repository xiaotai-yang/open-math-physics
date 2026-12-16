import Gibbs.Refinement.Radii

/-! # A correction with bounded propagation and a quadratic improvement -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

def size (d : ℕ) := mass d (shape d)
def room (d : ℕ) := tolerance d (shape d)
def costAt (d : ℕ) := colCost d (shape d)
def stepCost (d : ℕ) (δ η : ℝ) := 4*η + 6*costAt d * ((size d * δ)^2+((size d * δ)^2+η))

lemma size_pos (d : ℕ) : 0 < size d := mass_pos _ _
lemma room_pos (d : ℕ) : 0 < room d := tol_pos _ _
lemma cost_pos (d : ℕ) : 0 < costAt d := col_pos _ _

lemma scalar_bound {C u : ℝ} (p : 0 < C) (q : 0 ≤ η) :
    2*(4*η^2 + 16*(C * (u^2+(u^2+η)))^2) ≤
      (4*η+6*C*(u^2+(u^2+η)))^2 := by
  let P := C * (u^2+(u^2+η))
  have h : 0 ≤ P := mul_nonneg p.le (add_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) q))
  rw [mul_assoc 6]
  change 2*(4*η^2+16*P^2) ≤ (4*η+6*P)^2
  nlinarith [mul_nonneg q h]

lemma enough (d : ℕ) (δ : ℝ) (q : 0 ≤ η) :
    2*(4*η^2 + 16*(costAt d * ((size d*δ)^2 + ((size d*δ)^2 + η)))^2) ≤
      stepCost d δ η ^ 2 := 
  scalar_bound (cost_pos d) q

structure Good (H : Sample d) (w : Vacuum ((Layout.data d).pair G)) (s : ℕ) (δ : ℝ)
    (Ω : Op (Block H × G.V H.sites)) : Prop where
  range : Range ((Layout.data d).pair G) (Λ := H.sites) Ω (reach d s)
  sparse : Sparse w (w.residual range (reference H)) (2*pitch d s) δ

def Change (D : Layout d) {Λ : Region d} (s : ℕ) (δ : ℝ) (V : Op (D.V Λ)) :=
  ∃ b, Run D Λ (pitch d s) b (2*(size d*δ)) (Λ.image (index (pitch d s))) V

lemma Good.relax (h : Good H w s δ Ω) (p : 0 ≤ δ) (q : δ ≤ η) :
    Good H w s η Ω := by
  refine ⟨h.range,fun I i k => ?_⟩
  exact (h.sparse I i k).trans (pow_le_pow_left₀ p q 2)

theorem Good.improve (h : Good H w s δ Ω) (x : 0 < s) (q : 0 ≤ η)
    (j : 0 ≤ δ) (small : δ ≤ room d) (v : H ∈ F)
    (p : DoubleAt F (test d+6) 6 (128*s) (η^2)) :
    ∃ Z : Op (Block H × G.V H.sites), Change ((Layout.data d).pair G) (Λ := H.sites) s δ Z ∧
      Good H w (zoom d*s) (stepCost d δ η) (Ω*Z) := by
  have y := pitch_pos d x
  have e := from_double y (separation d s).1 (test_bounds d s).1 p v
  have l := h.sparse.grow y (shape d)
  have r := mass_pos d (shape d)
  obtain ⟨Z,z,⟨past,a⟩,b⟩ := apply_correction (σ := reference H) (w := w) (M := shape d) (δ := mass d (shape d)*δ) h.range y (separation d s).2
    (mul_nonneg r.le j) q l e (toll j small)
  have t := widen (h.range.compose z) (growth_space d s)
  exact ⟨Z,⟨_,a⟩,t,next_sparse (H := H) (G := G) (w := w) (n := 2*pitch d (zoom d*s)) h.range z t b (test_bounds d s).2
    (biggest d s) p v (enough d δ q)⟩

end Refinement
end Gibbs
