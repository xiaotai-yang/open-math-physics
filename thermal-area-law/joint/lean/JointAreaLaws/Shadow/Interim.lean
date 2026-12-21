import JointAreaLaws.Shadow.History
import JointAreaLaws.Channel.Node

/-! An entry bound for every intermediate compressed table. The same determinant estimate applies at any prefix of the levels. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Kernel
variable {k n j d m : ℕ} {t u v δ ε s : ℝ}

theorem time_mono (h : j ≤ n) : (ticks j:ℝ) ≤ ticks n := by
  rw [ticks_eq,ticks_eq];exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem shorten {X : Type} [Fintype X] (hb : Scan.Budget X k n d m s δ ε) (hj : j ≤ n) :
    Scan.Budget X k j d m s δ ε := by
  have he : 0 ≤ ε := (show 0 ≤ (Fintype.card X:ℝ)^2*(4*d*δ) by
    have := hb.threshold;positivity).trans hb.drop
  exact ⟨hb.nonnegative,hb.threshold,hb.rank,hb.cap,hb.drop,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) he).trans hb.small,
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (time_mono hj)
      hb.nonnegative)) (by positivity)).trans hb.minors⟩

theorem entry_size {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq X]
    (P : Table A B X) (a : A) (b : B) (x y : X) : ‖P a b x y‖ ≤ size P := by
  apply (entry_le_norm _ _ _).trans
  apply le_of_sq_le_sq _ (size_nn _)
  rw [size_sq]
  exact (single_le_sum (f := fun i => ‖P a i‖^2) (fun _ _ => sq_nonneg _) (mem_univ b)).trans
    (single_le_sum (f := fun i => ∑ b,‖P i b‖^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))

def Controlled {X : Type} [Fintype X] (M : Scan.Small d X) (n : ℕ) (δ r : ℝ) :=
  ∀ k ≤ n,∀ T : ℕ → Scan.Level d, Scan.Valid M T δ k →
    ∀ p,‖vector (Scan.values M T k) p‖ ≤ r

variable {X Y A B : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] [∀ i,Nonempty (W i)]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [NeZero d] {Q : Channel.Node d (Space X Y W) A B}

theorem controlled (hg : Q.Good n t u v δ)
    (hb : Scan.Budget (Space X Y W) k n d m (u+v+t) δ ε) :
    Controlled Q.start n δ (Fintype.card (Space X Y W) * exp (ticks n*(u+v+t))) := by
  intro j hj T ht p
  have he := Scan.compression ht hg.transfer hg.bound hg.left hg.right (shorten hb hj)
  exact ((entry_size _ _ _ _ _).trans he.2.2.2).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (time_mono hj) hb.nonnegative)) (by positivity))

omit [NeZero d] in
theorem coefficients {J X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : J → Matrix X Y ℂ} {U : Matrix X (Fin d) ℂ} (h : Scan.Scanned M δ U) (hp : 0 < δ)
    (a : X) (b : Fin d) : ‖U a b‖ ≤ 1 := by
  classical
  obtain ⟨l,L,_,he,rfl⟩ := h
  exact frame_unit he hp d _ _

omit [NeZero d] in
theorem Checked.bounds {X : Type} [Fintype X] {M : Scan.Small d X} {T : ℕ → Scan.Level d}
    (h : Checked M T δ k) (hp : 0 < δ) (j : ℕ) (a : Scan.PairIndex d) (b : Fin d) :
    ‖(T j).left a b‖ ≤ 1 ∧ ‖(T j).right a b‖ ≤ 1 := by
  rcases lt_or_ge j k with he|he
  · exact ⟨coefficients (h.1 j he).1 hp _ _,coefficients (h.1 j he).2 hp _ _⟩
  rw [h.2 j he];simp [blank]


end JointAreaLaws.Shadow
