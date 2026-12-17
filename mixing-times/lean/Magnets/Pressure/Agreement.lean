import Magnets.Pressure.Average
import Gibbs.Sweep.Boundary

/-! # Exterior changes have vanishing average influence on fixed patches -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}
open Gibbs.Response
variable {I : Region 2} {o z₀ : Site 2} {D : Energy (Bits Λ)} {α β J : ℝ} {R : ℕ}

open Gibbs.Crossing
variable {F : Family 2}

lemma layer_choice (p : 0 < u) (k : 0 < C) (b : 0 ≤ J) :
    ∃ n : ℕ, 0 < n ∧ ∀ y : ℝ, 0 ≤ y → C*(4*(J*(y/n))) ≤ u*y := by
  obtain ⟨n,h⟩ := exists_nat_gt (C*4*J/u)
  have v := lt_of_le_of_lt (show 0 ≤ C*4*J/u by positivity) h
  have e := (div_lt_iff₀' p).mp h
  refine ⟨n,by exact_mod_cast v,fun y z => ?_⟩
  calc
    _ = C*4*J*y/n := by ring
    _ ≤ _ := by
      rw [div_le_iff₀ v]
      linarith only [mul_le_mul_of_nonneg_right e.le z]

theorem MeanBound.agreement (h : MeanBound F) (k : Regular F) : MeanAgreement F := by
  obtain ⟨R,J,b⟩ := k
  intro α ℓ ε p
  let z : ℝ := (2*(α:ℝ)+5)^2
  have y : 0 < z := by unfold z;positivity
  let u := ε/(2*z)
  have q : 0 < u := by unfold u;positivity
  obtain ⟨C,m,v⟩ := h ℓ u q
  obtain ⟨n,j,c⟩ := layer_choice q m b.nonneg
  filter_upwards [eventually_ge_atTop (2*(ℓ+n*R)+1)] with r t H i I l a f E
  have o : r/2+(ℓ+n*R) ≤ r := by omega
  obtain ⟨σ,e,d⟩ := buffer b i j (double_hood o) hood_sub E
  let S := hood H.sites I r
  let T := hood H.sites I (r/2)
  have g : C*σ.entropy H.target ≤ u*S.card :=
    (mul_le_mul_of_nonneg_left d m.le).trans (c _ (by positivity))
  have x : u*T.card ≤ u*S.card :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (hood_mono (Nat.div_le_self r 2)))) q.le
  have w : (S.card:ℝ) ≤ z*(r:ℝ)^2 := clip f a l (by omega)
  calc
    _ = ∑ x ∈ T, discrepancy ℓ σ H.target x := sum_congr rfl e
    _ ≤ u*S.card + u*S.card := (v H i σ T).trans (add_le_add g x)
    _ ≤ u*(z*(r:ℝ)^2) + u*(z*(r:ℝ)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left w q.le) (mul_le_mul_of_nonneg_left w q.le)
    _ = _ := by unfold u;field_simp;ring

theorem agreement (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) :
    MeanAgreement (unfrustrated 2 R β J) :=
  (average R p k).agreement (unfrustrated_regular 2 R p k)

theorem boundary (R : ℕ) (p : 0 ≤ β) (k : 0 ≤ J) :
    Boundary (unfrustrated 2 R β J) :=
  (agreement R p k).boundary (unfrustrated_regular 2 R p k) (clusters R p k)

end Magnets.Lee.Flow
