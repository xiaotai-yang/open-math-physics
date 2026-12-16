import Gibbs.Refinement.Amplify

/-! # The cost of a correction depends on the initial support -/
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

def localCost (d a : ℕ) : ℝ := count d (a+2) * (4*size d)

lemma local_pos (d a : ℕ) : 0 < localCost d a := by
  have b := size_pos d
  unfold localCost count
  positivity

lemma fits (p : 0 < s) (h : Small I a) (Λ : Region d) :
    Small (hood Λ I (reach d s)) ((a+2)*pitch d s) := by
  have b := Nat.le_mul_of_pos_right a (pitch_pos d p)
  have c : reach d s ≤ pitch d s := by unfold pitch; omega
  exact fun _ x _ y => (small_hood h _ _ _ x _ y).mono (by rw [add_mul]; omega)

lemma change_bound (p : 0 < s) (q : 0 ≤ δ) (t : Change D (Λ := Λ) s δ V)
    (j : Placed D f i A) (e : Small I ((a+2)*pitch d s)) :
    ‖act (f V) A-A‖ ≤ localCost d a * ‖A‖ * δ := by
  obtain ⟨b,h⟩ := t
  have k := size_pos d
  exact (amplify_bound h j (pitch_pos d p) e (by positivity)).trans_eq
    (by unfold localCost; ring)

lemma back_isometry (u : X ∈ unitary _) (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (A : Op μ) :
    ‖back (f X) A‖ = ‖A‖ := by
  rw [←Rotation.act_norm (map_unitary f u) (back _ _),undo (map_unitary f u)]

lemma correction (p : 0 < s) (q : 0 ≤ δ) (u : Range D X (reach d s))
    (t : Change D (Λ := Λ) s δ V) (j : Placed D f i A) (e : Small I a) :
    dist (act (f (X*V)) A) (act (f X) A) ≤ localCost d a * ‖A‖ * δ ∧
    dist (back (f (X*V)) A) (back (f X) A) ≤ localCost d a * ‖A‖ * δ := by
  have k := fits p e Λ
  rw [map_mul,dist_eq_norm,dist_eq_norm,Rotation.act_mul,←Rotation.act_sub,
    Rotation.act_norm (map_unitary f u.unit),back_mul]
  constructor
  · exact change_bound p q t j fun _ x _ y => k _ (sub_hood i x) _ (sub_hood i y)
  · have h := change_bound p q t (j.pull u.pull) k
    rw [back_isometry u.unit] at h
    obtain ⟨b,r⟩ := t
    rwa [back_change (map_unitary f r.unit)]

end Refinement
end Gibbs
