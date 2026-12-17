import Magnets.Ring.Derivatives

/-! # Physical annular inequality for any insertion satisfying the test bounds -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable (G : Prepared D o n r X K M ε)

def responseSum (ρ : State (Bits Λ)) (o : Site 2) (n : ℕ) (P : Op (Bits Λ)) :=
  -(ρ.mean (secondAt o n 0 P)).re - (ρ.mean (secondAt o n 1 P)).re -
    (ρ.mean (secondAt o n 2 P)).re

structure Admissible (D : Energy (Bits Λ)) (o : Site 2) (n : ℕ) (P : Op (Bits Λ))
    (u δ ε : ℝ) : Prop where
  central : Central (cuff Λ o n) P
  herm : P.IsHermitian
  inside : ∀ a f, Windowed o n 0 f → spin Λ a f ◃ₘ P = 0
  bound : Controlled (insertTest D.gibbs (cuff_sub : cuff Λ o n ⊆ Λ) P) u δ
  nonneg : 0 ≤ u
  tiny : 0 ≤ δ
  error : ε*‖P‖ ≤ δ

lemma Prepared.valid (G : Prepared D o n r X K M ε)
    (d : Admissible D o n P u δ ε) (h : Windowed o n 0 f) :
    Pairing X (insertTest D.gibbs cuff_sub P) δ M f := by
  have b : Windowed o n 0 (star f) := by simpa only [star_zero] using h.adjoint
  exact ⟨G.active d.central h (fun a => d.inside a _ h) d.error,
    G.active d.central b (fun a => d.inside a _ b) d.error⟩

include G in
theorem Prepared.estimate (g : 0 < N) (h : N ≤ r) (e : n = outer r N)
    (d : Admissible D o n P u δ ε) :
    responseSum D.gibbs o n P ≤ gainFactor K*u/N + 114*δ*M^6 := by
  subst n
  let m := insertTest D.gibbs (cuff_sub : cuff Λ o (outer r N) ⊆ Λ) P
  let Y : Stack X (macroSpin o (outer r N)) m r N K u δ M :=
    { expansion := G.expansion
      positive := g
      fits := h
      profile := macro_profile o G.pos G.large
      allow := G.allow
      bound := d.bound
      real := insert_real _ d.herm d.central _
      small := d.tiny
      cost := d.nonneg
      large := G.norm (macro_window G.pos o)
      band := fun i q => concrete o (scale_pos g h i) (side_le g q.le) G.large
      valid := fun i _ x _ => G.valid d (wave_window G.pos (scale_pos g h i) o x) }
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ G.allow.big
    (by decide : 1 ≤ 6)) d.tiny
  rw [pow_one] at k
  unfold responseSum
  have b := G.double (P:=P) (δ:=δ)
  have l := Y.annular
  unfold m at l
  linarith only [b 0 d.central d.error,b 1 d.central d.error,b 2 d.central d.error,l,k]

end Magnets.Ward
