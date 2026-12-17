import Magnets.Coins.Project

/-! # Russo's formula using closed edges and arbitrary real-valued functions -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

def rise (K : Finset α) (f : Finset α → ℝ) (F : Finset α) :=
  ∑ i ∈ K, (f (insert i F) - f F)

lemma rise_open (m : i ∉ K) (f : Finset α → ℝ) (F : Finset α) :
    rise (insert i K) f (insert i F) = rise K (fun G => f (insert i G)) F := by
  rw [rise,rise,sum_insert m,insert_idem,sub_self,zero_add]
  exact sum_congr rfl fun j _ => by rw [insert_comm j]

lemma rise_insert (m : i ∉ K) (p : ℝ) (f : Finset α → ℝ) :
    expect p (insert i K) (rise (insert i K) f) =
      (1-p) * (expect p K (fun F => f (insert i F)) - expect p K f + expect p K (rise K f))
      + p * expect p K (rise K (fun F => f (insert i F))) := by
  rw [expect_insert m,←expect_sub,←expect_add]
  congr 2
  · exact expect_congr p fun F _ => by rw [rise,sum_insert m];rfl
  exact expect_congr p fun F _ => rise_open m f F

lemma russo (k : p < 1) (K : Finset α) (f : Finset α → ℝ) :
    HasDerivAt (fun t => expect t K f) (expect p K (rise K f)/(1-p)) p := by
  induction K using Finset.induction_on generalizing f with
  | empty => simpa [expect_empty,rise] using hasDerivAt_const p (f ∅)
  | @insert i K m ih =>
    have h := (((hasDerivAt_id' p).const_sub 1).mul (ih f)).add
      ((hasDerivAt_id' p).mul (ih (fun F => f (insert i F))))
    have a : (fun t => expect t (insert i K) f) =
        (fun t => (1-t) * expect t K f + t * expect t K (fun F => f (insert i F))) :=
      funext (fun t => expect_insert m t f)
    rw [a,rise_insert m]
    convert h using 1
    have z : 0 < 1-p := by linarith
    field_simp
    ring

end Magnets
