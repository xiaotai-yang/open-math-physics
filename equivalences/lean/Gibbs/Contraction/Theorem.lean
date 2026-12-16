import Gibbs.Contraction.Cost
import Gibbs.Conditioning.Measurement

/-!
# Contraction through one shell

An estimate on the full shell is multiplied by the half diameter at
the shorter radius. No mixing condition on restrictions is involved.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {B C : Exterior H.sites S} {i : I ⊆ H.sites} {l w : ℝ}

lemma CloseOn.relax (a : CloseOn H B C i l) (t : l ≤ w) : CloseOn H B C i w :=
  fun X h k => (a X h k).trans t

lemma mem_annulus {x : Site d} : x ∈ annulus Λ I r ↔
    x ∈ hood Λ I (4*r) ∧ x ∉ hood Λ I (3*r) :=
  ⟨fun h => ⟨annulus_sub h,(mem_sdiff.mp (mem_sdiff.mp h).1).2⟩,fun h => mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨hood_sub h.1,h.2⟩,fun k => (mem_sdiff.mp k).2 h.1⟩⟩

end Contraction
open Contraction
variable {d R : ℕ} {J : ℝ} {F : Family d}

/-- All distances in this statement are half trace distances. -/
theorem Bounds.shell_contraction (b : Bounds F R J) :
    ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
      ∀ H ∈ F, ∀ {I : Region d} {r : ℕ}, R ≤ r → ∀ (i : I ⊆ H.sites), I.Nonempty →
      ∀ B C : Exterior H.sites (hood H.sites I (4*r)), ∀ l w : ℝ, 0 ≤ l → 0 ≤ w →
      Diameter H i (hood H.sites I r) l →
      CloseOn H B C (annulus_sub.trans hood_sub : annulus H.sites I r ⊆ H.sites) w →
      CloseOn H B C i (l*w + K * ((hood H.sites I (4*r)).card:ℝ)^3 * exp (-a*r)) := by
  obtain ⟨L,c,p,q,t⟩ := post b
  have hc := windowRate_pos d R b.nonneg
  have hn : 0 ≤ estimateConstant d R J := by unfold estimateConstant;positivity
  let a := min (windowRate d R J/2/2) c
  refine ⟨estimateConstant d R J + 2*L,a,by positivity,lt_min (by positivity) q,?_⟩
  intro H v I r r' i h B C l w y z k m
  have u : hood H.sites I (3*r) ⊆ hood H.sites I (4*r) := hood_mono (by omega)
  have e := t H v r' i (annulus_sub.trans hood_sub) h u hood_sub annulus_off
  apply (annular b v i B C e k m (by positivity) y z).relax
  let n := ((hood H.sites I (4*r)).card:ℝ)
  have d₁ : predictionError H I R J r ≤ estimateConstant d R J * n^3 * exp (-a*r) :=
    (prediction_bound b.nonneg (b.incident H v) i h r).trans
      (mul_le_mul_of_nonneg_left (exp_weaken (min_le_left _ _) (Nat.cast_nonneg _))
        (mul_nonneg hn (pow_nonneg (Nat.cast_nonneg _) _)))
  have d₂ : L*((hood H.sites I (3*r)).card:ℝ)^3*exp (-c*r) ≤ L*n^3*exp (-a*r) :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card u)) _) p.le)
      (exp_weaken (min_le_right _ _) (Nat.cast_nonneg _)) (exp_pos _).le (by unfold n;positivity)
  apply (add_le_add (add_le_add le_rfl d₁) (mul_le_mul_of_nonneg_left d₂ zero_le_two)).trans
  exact le_of_eq (by unfold n; ring)

end Gibbs
