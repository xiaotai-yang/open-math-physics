import Gibbs.Bicolor.Weights
import Gibbs.Marked.Expansion

/-! # Zero-freeness from separation of the check fibers -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}

open Marked

variable {D W : Interaction d}

lemma cancel_trace (H J : Op (Bits Λ)) :
    trace (NormedSpace.exp (-H) * relative H J) = partition (H+J) := by
  rw [relative,← Matrix.mul_assoc,← Matrix.mul_assoc,time_neg H,time_pair,
    trace_mul_comm,← Matrix.mul_assoc,time_pair,
    show (1:ℝ)/2 + (-1 + 1/2) = 0 by norm_num,time_zero,Matrix.one_mul,partition]

lemma partition_sum (h : coded Z (total Λ D) p) (u : Expansion Λ D W k p F) :
    Dilute.Z (weight Z p F) (flagset Z) * multiplicity Z =
      (((1+p)^Λ.card : ℝ) : ℂ) * partition (total Λ D + total Λ W) := by
  rw [h.sum,u.formula]
  erw [Matrix.mul_smul,trace_smul,cancel_trace]
  erw [← Complex.coe_smul,smul_eq_mul]

lemma decrease {F' : Flags d → ℂ} {q c : ℝ} (i : 0 ≤ q) (j : q ≤ c) (h : Bound (flagset Z) q F') :
    Bound (flagset Z) c F' :=
  fun _ u => (h _ u).trans (pow_le_pow_left₀ i j _)

theorem safe (n : 0 < p) (a : Scale d R L) (l : k+k ≤ R) (r : R ≤ L)
    (u : Expansion Λ D W k p F) (g : p*2 ≤ a.q)
    (h : coded Z (total Λ D) p) (s : SplitAt Z k R L ∅ ∅) :
    partition (total Λ D + total Λ W) ≠ 0 := by
  have w := weight_bound Z n.le (by norm_num : (1:ℝ) ≤ 2) u.bound
  have e := initial Z p u.empty
  have f : Factors (space d R) Λ F := by
    intro A i B j m
    exact u.factors _ i _ j (fun _ x _ y k' => m _ x _ y (Near.mono k' (by omega)))
  have v := splits s l r
    (fun T i => (u.local_op T i).weaken (sub_hood i)) f p
  have t := a.nonzero r (sparse _) (decrease (by positivity) g w)
    (by rw [e];exact one_ne_zero) v
  intro z
  have y := partition_sum h u
  rw [z,mul_zero] at y
  exact mul_ne_zero t (Complex.ofReal_ne_zero.mpr (multiplicity_pos Z).ne') y

theorem nonvanishing (d k R L : ℕ) (J : ℝ) (n : 0 < p) (a : Scale d R L)
    (l : k+k ≤ R) (r : R ≤ L) (g : p*2 ≤ a.q) (b : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Λ : Region d} {D W : Interaction d} {Z : Code Λ},
      Base Λ D k J → coded Z (total Λ D) p → SplitAt Z k R L ∅ ∅ →
      RangeOn Λ W b → Incident Λ W δ → partition (total Λ D + total Λ W) ≠ 0 := by
  obtain ⟨δ,o,t⟩ := Marked.uniform d k J n b
  refine ⟨δ,o,?_⟩
  intro Λ D W Z h z q i j
  obtain ⟨Y,u⟩ := t h i j
  exact safe n a l r u g z q


end Gibbs.Bicolor
