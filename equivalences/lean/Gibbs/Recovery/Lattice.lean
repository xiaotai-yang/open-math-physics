import Gibbs.Recovery.Cut

/-! # Canonical extension through a finite-range noncommuting layer -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Recovery
variable {d R : ℕ} {Λ I Q X : Region d} {J : ℝ} {H : Interaction d}
  {S : Finset (Region d)}

open Expansion

def windowRate := rate
def windowConstant (d R : ℕ) (J : ℝ) :=
  (2 + pref d R J (has_tail d).choose * (1+piecesPerTerm d R)) *
    exp (windowRate d R J * (↑(R+R : ℕ)))

theorem windowRate_pos (d R : ℕ) (y : 0 ≤ J) : 0 < windowRate d R J := rate_pos d R y

theorem windowConstant_pos (d R : ℕ) (y : 0 ≤ J) : 0 < windowConstant d R J := by
  have u := pref_pos d R y (has_tail d).choose_spec.1.le
  have t := pieces_pos d R
  unfold windowConstant
  positivity

private lemma shift {w c P L x m : ℝ} {r q : ℕ} (y : 0 ≤ c) (p : 0 ≤ P) (l : 0 ≤ L)
    (b : 0 ≤ m) (d : x ≤ L*m) (t : w ≤ 2)
    (k : ∀ n : ℕ, q+n ≤ r → w ≤ P*(1+x)*exp (-c*n)) :
    w ≤ (2+P*(1+L))*exp (c*q)*(1+m)*exp (-c*r) := by
  rw [mul_right_comm _ (exp _),mul_assoc _ (exp _),← exp_add]
  have z : 1 ≤ 1 + m := by linarith
  have z' : 2 ≤ 2+P*(1+L) := le_add_of_nonneg_right (by positivity)
  rcases le_total r q with e|e
  · have g : 1 ≤ exp (c*q + -c*r) := one_le_exp_iff.mpr (by
      rw [neg_mul,← sub_eq_add_neg]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) y))
    exact t.trans (le_trans z' ((le_mul_of_one_le_right (by positivity) z).trans
      (le_mul_of_one_le_right (by positivity) g)))
  · have v : c*q + -c*r = -c*((r-q : ℕ):ℝ) := by rw [Nat.cast_sub e];ring
    rw [v]
    apply (k (r-q) (by omega)).trans
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have u : 1+x ≤ (1+L)*(1+m) := by linarith
    apply (mul_le_mul_of_nonneg_left u p).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}
  {u : I ⊆ Λ} {z : Q ⊆ Λ} (a : Frame u g (f.comp j)) (b : Frame z g f)
variable [Nonempty ι] [Nonempty κ] [Nonempty μ] {D : Energy μ} {r : ℕ}

include a b in
/-- The terms A and V can be arbitrary and can act on additional end systems.
Only the original qubit interaction H contributes to the constants. -/
theorem lattice_window (h : I.Nonempty) (k : hood Λ I r ⊆ Q)
    (t : HermitianOn Λ H) (m : RangeOn Λ H R) (y : 0 ≤ J) (w : Incident Λ H J)
    {A : Op ι} {V : Op μ} (e : A.IsHermitian) (c : V.IsHermitian)
    (o : ∀ Y, Commute V (f Y)) (v : D.mat = g (total Λ H) + f (j A) + V) :
    windowGap D.gibbs j f ≤
      windowConstant d R J * (1 + cutMass Λ I H) * exp (-windowRate d R J * r) := by
  obtain ⟨p⟩ := outside t m I
  have s := (has_tail d).choose_spec
  apply shift (windowRate_pos d R y).le (pref_pos d R y s.1.le).le
    (pieces_pos d R).le cut_nonneg (cut_source p) (window_trivial _ _ _)
  intro n hn
  exact p.window a b h s y w ((hood_mono (by omega : R+n+R ≤ r)).trans k)
    (p.from_energy a b t e c o v)

end Gibbs.Recovery
