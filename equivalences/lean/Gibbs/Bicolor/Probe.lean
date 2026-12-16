import Gibbs.Bicolor.Local

/-! # Testing the conditional vectors -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

def probe (F : Region d → Op (Bits Λ)) (J : Op (Bits Λ)) (X : Region d) :=
  (F X)ᴴ * J * F X

def read (Z : Code Λ) (p : ℝ) (F : Region d → Op (Bits Λ)) (J : Op (Bits Λ)) :=
  weight Z p (probe F J)

def mass (Z : Code Λ) (p : ℝ) (F : Region d → Op (Bits Λ)) (U : Flags d) :=
  ‖read Z p F 1 U‖

lemma form_pos (Z : Code Λ) (n : 0 < p) (F : Region d → Op (Bits Λ)) (U : Flags d) :
    0 ≤ read Z p F 1 U := by
  rw [read,weight,probe,Matrix.mul_one]
  have y : 0 ≤ (p:ℂ) ^ U.card := Complex.nonneg_iff.mpr (by
    rw [← Complex.ofReal_pow];exact ⟨pow_nonneg n.le _,rfl⟩)
  exact mul_nonneg y (view_psd _ _ (posSemidef_conjTranspose_mul_self _))

lemma cx_mass (Z : Code Λ) (n : 0 < p) (F : Region d → Op (Bits Λ)) :
    cx (mass Z p F) = read Z p F 1 :=
  funext fun U => pos_real (form_pos Z n F U)

lemma positive_mass (Z : Code Λ) (p : ℝ) (F : Region d → Op (Bits Λ)) :
    Dilute.Positive (flagset Z) (mass Z p F) :=
  fun _ _ => norm_nonneg _

lemma mass_start (Z : Code Λ) (p : ℝ) (e : F ∅ = 1) : mass Z p F ∅ = 1 := by
  rw [mass,read,initial Z p (F := probe F 1) (by simp [probe,e]),norm_one]

lemma domination (Z : Code Λ) (p : ℝ) (F : Region d → Op (Bits Λ)) (j : ‖J‖ ≤ 1) :
    Dom (flagset Z) (read Z p F J) (mass Z p F) := by
  intro U _
  simp only [mass,read,weight,norm_mul,probe,Matrix.mul_one]
  exact mul_le_mul_of_nonneg_left (view_dominated _ _ _ j) (norm_nonneg _)

lemma controlled (Z : Code Λ) (n : 0 < p) (l : 1 ≤ c) (e : p*(c*c) ≤ q)
    (h : ∀ T ⊆ Λ, ‖F T‖ ≤ c^T.card) : Bound (flagset Z) q (mass Z p F) := by
  have b (T) (i : T ⊆ Λ) : ‖probe F 1 T‖ ≤ (c*c)^T.card := by
    rw [probe,Matrix.mul_one,mul_pow]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_self_le_mul_self (norm_nonneg _) (h T i)
  have a := decrease (by have := zero_le_one.trans l; positivity) e
    (weight_bound Z n.le (one_le_mul_of_one_le_of_one_le l l) b)
  intro U i
  rw [mass,norm_norm]
  exact a _ i

lemma mass_positive (Z : Code Λ) (p : ℝ) (e : F ∅ = 1) :
    0 < Dilute.Z (mass Z p F) (flagset Z) := by
  have k : 0 < mass Z p F ∅ := by rw [mass_start _ _ e]; exact zero_lt_one
  exact k.trans_le (single_le_sum (fun U i => positive_mass Z p F U (mem_powerset.mp i))
    (mem_powerset.mpr (empty_subset _)))


end Gibbs.Bicolor
