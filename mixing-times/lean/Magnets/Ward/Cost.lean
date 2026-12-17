import Magnets.Ward.Join

/-! # Arithmetic for two spatial scales -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}


def crossFactor (K : ℝ) := 16000*K^10 + 243*K^7
lemma crossFactor_pos (j : 1 ≤ K) : 0 < crossFactor K := by unfold crossFactor;positivity

lemma paired_nonneg (j : 1 ≤ K) (b₀ : 0 ≤ u) (i : 0 < n) (q : 0 < t) (s : ℕ) :
    0 ≤ pairedError (K:=K) (n:=n) (t:=t) u s := by
  have k := tolerance_pos j i q (3*s)
  have a := invs_pos i
  unfold pairedError localFactor
  positivity

lemma paired_bound (j : 1 ≤ K) (b₀ : 0 ≤ u) (i : 0 < n) (p : 0 < s) (q : 0 < t) :
    K*n*invs s*pairedError (K:=K) (n:=n) (t:=t) u s ≤ crossFactor K*u*loss n t s := by
  have h := invs_pos i
  have y := invs_pos q
  have d :
      K*n*invs s*pairedError (K:=K) (n:=n) (t:=t) u s =
        16000*K^10*u*(s*invs t) + 81*K^7*u*(t*invs n+3*s*invs t) := by
    unfold pairedError localFactor rate tolerance loss invs
    push_cast
    field_simp
    ring
  rw [d,crossFactor,loss]
  linarith only [show 0 ≤ K^10*u*t*invs n by positivity,
    show 0 ≤ K^7*u*t*invs n by positivity]

def mixedCost (K u δ M : ℝ) (n t s : ℕ) :=
  23*δ*M^6 + u*(crossFactor K*loss n t s + 3*bandFactor K*loss n s 1)

variable (W : Band h n t K) (V : Band h n s K)

lemma Band.total_cost (j : 1 ≤ K) (b₀ : 0 ≤ u) (i : 0 ≤ δ) (q : K*n ≤ M)
    (v : 1 ≤ M) (p : 0 < t) :
    V.all.card*(V.weight*(23*δ*M^5 + pairedError (K:=K) (n:=n) (t:=t) u s)) +
      u*(3*(bandFactor K*loss n s 1)) ≤ mixedCost K u δ M n t s := by
  have y := V.count j q
  have a := mul_le_mul_of_nonneg_right y (show 0 ≤ 23*δ*M^5 by positivity)
  have b := (mul_le_mul_of_nonneg_right V.mass (paired_nonneg j b₀ V.large p s)).trans
    (paired_bound j b₀ V.large V.positive p)
  unfold mixedCost
  linarith only [a,b]

end Magnets.Ward
