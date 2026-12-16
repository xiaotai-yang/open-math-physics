import Gibbs.Front.Propagation
import Gibbs.Analysis.Speed

/-! # Finite propagation for the doubled Hamiltonian -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {p q : Index d} {V : Finset (Index d)} {Y : Index d → Op μ}
open scoped Classical

def LocalStart (Y : Index d → Op μ) (V : Finset (Index d)) (h : I.Nonempty) (A : Op μ) :=
  ‖A‖ ≤ 2 ∧ ∀ p ∈ V, p.2 < radius h p.1 → Commute A (Y p)

lemma Series.initial (g : Series Y a V) (j : 0 < a) (l : LocalStart Y V h A)
    (p : Index d) (z : p ∈ V) :
    ‖test Y p A‖ ≤ 4*weight a h p := by
  rcases lt_or_ge p.2 (radius h p.1) with r|r
  · rw [test,ham_commute 1 (l.2 p z r),norm_zero]
    exact mul_nonneg (by norm_num) (pos a h p).le
  apply (g.norm z _).trans
  apply (mul_le_mul_of_nonneg_left l.1 (by positivity)).trans
  rw [show 2*exp (-(5*a)*p.2)*2 = 4 * exp (-(5*a)*p.2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [weight,decay,←exp_add,exp_le_exp]
  have k : (radius h p.1:ℝ) ≤ p.2 := Nat.cast_le.mpr r
  linarith only [mul_le_mul_of_nonneg_left k j.le,mul_nonneg j.le (Nat.cast_nonneg p.2)]

lemma Series.speed (g : Series Y a V) (j : 0 < a) (t : 0 ≤ T) (c : 0 ≤ C)
    (z : 0 < D) (e : ∀ x, ∑ q ∈ V, cost a x q ≤ D) (l : LocalStart Y V h A)
    (y : 0 ≤ u) (p : Index d) (ip : p ∈ V) :
    ‖test Y p (flow (ham T (total Y C V)) u A)‖ ≤
      16*weight a h p * exp (4*(2*(T*C)*D)*u) := by
  have k (p) (hp : p ∈ V) (X : Op μ) : ‖test Y p X‖ ≤ 2*‖X‖ := by
    apply (g.norm hp X).trans
    have m : -(5*a)*p.2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right zero_le_two (exp_le_one_iff.mpr m)) (norm_nonneg X)
  have b (p : Index d) (_ : p ∈ V) (s : ℝ) (_ : 0 ≤ s) (X : Op μ) :
      ‖evolution (ham T (outer Y C V p)) s X‖ ≤ 2*‖X‖ :=
    (contract (g.real C (filter_subset _ _)) T s X).trans
      (le_mul_of_one_le_left (norm_nonneg _) one_le_two)
  simpa only [show (4:ℝ)*4 = 16 by norm_num] using
    (@finite_speed_to (Op μ) _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _) _
      V (weight a h) (fun p _ => pos a h p) (test Y) k
      (ham T (total Y C V)) (fun p => ham T (outer Y C V p)) b
      _ (by positivity) (g.defect_bound j t c h e)
      A 4 (by norm_num) (g.initial j l) u y p ip)

end Gibbs.Front
