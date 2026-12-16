import Gibbs.Refinement.Placed

/-! # Only gates meeting the support matter even after amplification -/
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

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {A B : Op μ} {X V : Op (D.V Λ)} {i : I ⊆ Λ}

variable {b : Site d → Op (D.V Λ)}

lemma near_map (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (h : ‖V-1‖ ≤ δ) :
    ‖f V-1‖ ≤ δ := by
  rw [←map_one f,←map_sub]
  exact (embed_norm _ _).trans h

lemma amplified (a : Run D Λ z b δ S V) (j : Placed D f i A) :
    ‖act (f V) A - A‖ ≤ (touches Λ z S I).card * (2*δ*‖A‖) := by
  induction a with
  | start => simp [Rotation.act_one,touches]
  | @step p P U V m h v _ l k =>
    rw [map_mul,Rotation.act_mul]
    by_cases w : Disjoint I (wide Λ z p)
    · rwa [no_touch w,act_idle (map_unitary f v.unit) (j.idle l w)]
    rw [yes_touch w m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (act (f U) A) _).trans
    rw [←Rotation.act_sub,Rotation.act_norm (map_unitary f h.unit)]
    exact add_le_add (act_change (map_unitary f v.unit) (near_map f v.near) A) k

lemma back_change {W : Op μ} (u : W ∈ unitary _) (A : Op μ) :
    ‖back W A - A‖ = ‖act W A - A‖ := by
  rw [← Rotation.act_norm u (back W A-A),Rotation.act_sub,undo u,norm_sub_rev]

lemma amplify_bound (a : Run D Λ z b δ S V) (j : Placed D f i A) (l : 0 < z)
    (k : Small I (M*z)) (q : 0 ≤ δ) :
    ‖act (f V) A - A‖ ≤ count d M * (2*δ*‖A‖) :=
  (amplified a j).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (touch_card l k)) (by positivity))

end Refinement
end Gibbs
