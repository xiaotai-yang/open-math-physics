import Gibbs.Recovery.Assemble

/-! # Window estimate at a fixed buffer width -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}
namespace Expansion
variable (p : Expansion Λ H S R)
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} (a : Frame u g (f.comp j)) (b : Frame z g f)

def rate (d R : ℕ) (J : ℝ) := (4*(velocity d R J+2))⁻¹
def pref (d R : ℕ) (J C : ℝ) := 32*(4+piecesPerTerm d R*J*C)

lemma rate_pos (d R : ℕ) (y : 0 ≤ J) : 0 < rate d R J :=
  inv_pos.mpr (mul_pos (by norm_num) (add_pos (velocity_pos _ _ y) (by norm_num)))

lemma pref_pos (d R : ℕ) (y : 0 ≤ J) {C : ℝ} (c : 0 ≤ C) : 0 < pref d R J C :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (pieces_pos _ _).le y) c))

lemma source_nonneg : 0 ≤ sourceMass H I S := sum_nonneg fun _ _ => norm_nonneg _

variable [Nonempty ι] [Nonempty κ] [Nonempty μ] {D : Energy μ} {r : ℕ} {C : ℝ}

lemma window (h : I.Nonempty) (c : TailConstant d C) (y : 0 ≤ J) (t : Incident Λ H J)
    (k : hood Λ I (R+r+R) ⊆ Q) (e : (p.toSpin a b).Represents D.mat) :
    windowGap D.gibbs j f ≤
      pref d R J C * (1+sourceMass H I S) * exp (-rate d R J * r) := by
  let s := 2 * rate d R J * r
  let K := piecesPerTerm d R * J * C
  have hs : 0 ≤ s := mul_nonneg (mul_nonneg (by norm_num) (rate_pos _ _ y).le) (by positivity)
  have hk : 0 ≤ K := mul_nonneg (mul_nonneg (pieces_pos _ _).le y) c.1.le
  have hg : 0 ≤ sourceMass H I S := source_nonneg
  have q := p.at_exit c y t k h u
  have exp_eq : -(1/2)*(r:ℝ) = -((velocity d R J+2)*s) := by
    have v := velocity_pos d R y
    unfold s rate
    field_simp
    ring
  rw [exp_eq] at q
  have m := e.exponential (D := D) (p.speed a b h y t) hs
    (mul_nonneg hk (add_nonneg zero_le_one hg)) q
  rw [show -(s/2) = -rate d R J * r by unfold s; ring] at m
  refine m.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  change 32 * (2 * (2 * sourceMass H I S) + 1 + K * (1 + sourceMass H I S)) ≤
    32 * (4 + K) * (1 + sourceMass H I S)
  linarith

end Expansion
end Gibbs.Recovery
