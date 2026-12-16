import Gibbs.Replica.Window
import Gibbs.Remote.Cost

/-! # Uniform recovery error in a layer of bounded aspect ratio -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Expansion
variable {d R r : ℕ} {Λ I Q : Region d} {H : Interaction d}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} {S : Finset (Region d)} {J C : ℝ}
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g₁ g₂ : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {a₁ : Frame u g₁ (f.comp j)} {a₂ : Frame u g₂ (f.comp j)}
  {b₁ : Frame z g₁ f} {b₂ : Frame z g₂ f}
  [Nonempty ι] [Nonempty κ] [Nonempty μ] {D : Energy μ}

def tollBound (d R : ℕ) (J : ℝ) :=
  2*pref d R J (has_tail d).choose * (1 + piecesPerTerm d R*J)

lemma charge (p : Expansion Λ H (pieces Λ I H) R) (u : I ⊆ Λ) (y : 0 ≤ J)
    (t : Incident Λ H J) :
    1+sourceMass H I (pieces Λ I H) ≤ (1+piecesPerTerm d R*J)*(1+(I.card:ℝ)) := by
  have r := p.cut_source.trans (mul_le_mul_of_nonneg_left (cut_budget u t) (pieces_pos _ _).le)
  linarith [mul_nonneg (pieces_pos d R).le y, Nat.cast_nonneg (α:=ℝ) I.card]

lemma toll_pos (d R : ℕ) (y : 0 ≤ J) : 0 < tollBound d R J := by
  unfold tollBound
  have := pref_pos d R y (has_tail d).choose_spec.1.le
  have := pieces_pos d R
  positivity

lemma recovery (a₁ : Frame u g₁ (f.comp j)) (a₂ : Frame u g₂ (f.comp j))
    (b₁ : Frame z g₁ f) (b₂ : Frame z g₂ f) (g : ∀ X Y, Commute (g₁ X) (g₂ Y))
    (h : I.Nonempty) (k : hood Λ I (R+r+R) ⊆ Q)
    (a : HermitianOn Λ H) (m : RangeOn Λ H R) (y : 0 ≤ J) (t : Incident Λ H J)
    {A : Op ι} {V : Op μ} (x : A.IsHermitian) (e : V.IsHermitian)
    (o : ∀ Y, Commute V (f Y))
    (v : D.mat = (g₁ (total Λ H) + g₂ (total Λ H)) + f (j A) + V) :
    ∃ P : Channel j f, CkgGap.trNorm (D.gibbs.mat - (P.send (D.gibbs.onAlgebra f)).mat) ≤
      2*sqrt (tollBound d R J * (1+(I.card:ℝ)) * exp (-rate d R J*r)) := by
  obtain ⟨p⟩ := outside a m I
  have q := disjoint_spins (a₁:=a₁) (a₂:=a₂) (b₁:=b₁) (b₂:=b₂) p g
  have w := window (D:=D) p q h (has_tail d).choose_spec y t k (assemble p q a x e o v)
  obtain ⟨P,b⟩ := recover D.gibbs D.faithful j f
  refine ⟨P,b.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (w.trans ?_)) zero_le_two)⟩
  unfold tollBound rate
  rw [mul_assoc (2*pref _ _ _ _) (1+piecesPerTerm _ _*_)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (charge p u y t)
      (mul_pos zero_lt_two (pref_pos _ _ y (has_tail d).choose_spec.1.le)).le)
    (exp_pos _).le

end Gibbs.Replica
