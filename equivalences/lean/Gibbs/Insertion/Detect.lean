import Gibbs.Insertion.Tested

/-! # A commutator test vanishes beyond the reachable set -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


structure Detects (S : Region d) (F : Op (Bits Λ) →L[ℂ] ℂ) (M : ℝ) : Prop where
  pos : 0 ≤ M
  size : ∀ X : Region d, X ⊆ Λ → ∀ B : Op (Bits Λ), Supported X B →
    ‖F B‖ ≤ M*exp (3*X.card)*‖B‖
  off : ∀ X : Region d, X ⊆ Λ → Disjoint X S → ∀ B : Op (Bits Λ), Supported X B → F B = 0

lemma miss_cone (z : Z ⊆ Λ) (y : Disjoint Z (hood Λ S k)) :
    Disjoint (hood Λ Z k) S := by
  apply disjoint_left.mpr
  intro x m t
  obtain ⟨_,v,h,p⟩ := mem_hood.mp m
  exact disjoint_left.mp y h (mem_hood.mpr ⟨z h,x,t,p.symm⟩)

lemma Detects.zero (q : Detects S F M) (r : RangeOn Λ D R) (i : Incident Λ D J)
    (j : 0 ≤ J) (z : Z ⊆ Λ) (p : Small Z R) (l : Z.Nonempty)
    (w : Disjoint Z (hood Λ S (k*R))) (t : Supported Z B) :
    F ((brack (total Λ D)^k) B) = 0 := by
  apply norm_le_zero_iff.mp
  have y : Z.card ≤ 1*((2*R+1)^d) := by simpa using small_card p l
  have e := tested F le_rfl r i j k z t y (fun T u _ A a => by
    rw [q.off T (u.trans hood_sub) (Disjoint.mono_left u (miss_cone z w)) A a,
      norm_zero,zero_mul])
  simpa using e

def growth (d R k : ℕ) (J : ℝ) :=
  exp (3*((1+k:ℕ):ℝ)*vol d R) * (Ordered.scale d R J ^ k * (k.factorial:ℝ))

lemma growth_nonneg (d R k : ℕ) (j : 0 ≤ J) : 0 ≤ growth d R k J := by
  have := Ordered.scale_nonneg d R j
  unfold growth
  positivity

end Gibbs.Insertion

