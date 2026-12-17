import Gibbs.Open3.Watch

/-! # A single transverse field for the real and complex estimates -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

variable {r : ℕ} {E : Region d} {ε ρ : ℝ}

lemma marks_small (h : 0 ≤ p) (j : 0 ≤ J) :
    marks p d 2 J * 2 ≤ p := by
  have l : 2 ≤ price d 2 J := by
    unfold price
    exact le_mul_of_one_le_left zero_le_two (Real.one_le_exp (by positivity))
  have z : 0 < price d 2 J := lt_of_lt_of_le zero_lt_two l
  rw [marks,mul_assoc,← mul_inv]
  apply mul_le_of_le_one_right h
  rw [inv_mul_le_iff₀ (mul_pos z z),mul_one]
  exact l.trans (le_mul_of_one_le_right z.le (price_ge d 2 j))

def Available (d r : ℕ) (J p ε ρ : ℝ) :=
  ∀ {Λ : Region d} {D W V : Interaction d} {box : Region d → Region d},
    Background Λ D 2 J → Cover Λ 2 box →
    RangeOn Λ W 0 → Incident Λ W (2*ε) → RangeOn Λ V r → Incident Λ V ρ →
    Masked Λ D (W + V) 2 p (masker Λ D (W + V) box p)

structure Steady (d : ℕ) (J p ε : ℝ) : Prop where
  pos : 0 < ε
  vary : ∀ r : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ Available d r J p ε ρ

lemma steady (d : ℕ) (J : ℝ) (n : 0 < p) :
    ∃ ε, Steady d J p ε := by
  obtain ⟨ε,h,f⟩ := fixed_first d 2 0 J n
  refine ⟨ε/2,half_pos h,fun r => ?_⟩
  unfold Available
  rw [show 2*(ε/2) = ε by ring]
  exact f r

lemma Steady.insert (a : Steady d J p ε) (h : Background Λ D 2 J) (c : Cover Λ 2 box)
    {W : Interaction d} (k : RangeOn Λ W 0) (l : Incident Λ W (2*ε)) :
    Masked Λ D W 2 p (masker Λ D W box p) := by
  obtain ⟨ρ,i,g⟩ := a.vary 0
  have u : RangeOn Λ 0 0 := fun _ _ n => (n rfl).elim
  have j : Incident Λ 0 ρ := fun _ _ => by simpa using i.le
  simpa only [add_zero] using g h c k l u j

lemma two_transverse (h : 0 < ε) : Incident Λ (transverse E ε) (2*ε) :=
  fun _ i => (transverse_incident h.le _ i).trans (by linarith)

lemma Steady.alone (a : Steady d J p ε) (h : Background Λ D 2 J) (c : Cover Λ 2 box) :
    Masked Λ D (transverse E ε) 2 p (masker Λ D (transverse E ε) box p) :=
  a.insert h c field_range (two_transverse a.pos)

end Gibbs.Open3
