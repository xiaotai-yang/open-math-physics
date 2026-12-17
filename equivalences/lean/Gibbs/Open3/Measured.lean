import Gibbs.Open3.Traces
import Gibbs.Open3.Cone

/-! # Local entries, diagonal products and column tests -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

lemma measured_one (p : ℝ) (e : F ∅ = 1) (s : Bits Λ) : measured p F ∅ s = 1 := by
  rw [measured_eq,e,card_empty,pow_zero,Matrix.one_apply_eq,mul_one]

lemma measured_reads (p : ℝ) (i : X ⊆ Λ) (m : Supported X (F A)) :
    Reads X (measured p F A) := by
  intro s t j
  rw [measured_eq,measured_eq,(show F A s s = F A t t from reads_diag i m s t j)]

lemma measured_product {H : Region d → Op (Bits Λ)}
    (p : ℝ) (i : X ⊆ Λ) (j : Y ⊆ Λ) (k : Disjoint X Y) (l : Disjoint A B)
    (m : Supported X (G A)) (n : Supported Y (H B)) (q : F (A ∪ B) = G A * H B) (s : Bits Λ) :
    measured p F (A ∪ B) s = measured p G A s * measured p H B s := by
  rw [measured_eq,measured_eq,measured_eq,card_union_of_disjoint l,pow_add,q,
    entry_product i j k m n]
  ring

lemma measured_bound (s : Bits Λ) (i : 0 ≤ p) (r : ‖F A‖ ≤ q ^ A.card) :
    ‖measured p F A s‖ ≤ (p*q) ^ A.card := by
  rw [measured_eq,norm_mul,norm_pow,Complex.norm_of_nonneg i,mul_pow]
  exact mul_le_mul_of_nonneg_left ((entry_le_norm _ _ _).trans r) (pow_nonneg i _)

lemma measured_positive (s : Bits Λ) (i : 0 ≤ p) (r : (F A).PosSemidef) :
    Bright (measured p F A s) := by
  rw [measured_eq,← Complex.ofReal_pow]
  exact (Bright.real (pow_nonneg i _)).mul (pos_real r.diag_nonneg)

lemma measured_dom (p : ℝ) (F : Region d → Op (Bits Λ)) (n : ‖M‖ ≤ 1)
    (A : Region d) (s : Bits Λ) :
    ‖measured p (probe F M) A s‖ ≤ ‖measured p (probe F 1) A s‖ := by
  rw [measured_eq,measured_eq,norm_mul,norm_mul,probe,probe,Matrix.mul_one]
  exact mul_le_mul_of_nonneg_left (col_test _ _ n) (norm_nonneg _)

def extract (s : Bits Λ) : Op (Bits Λ) →L[ℂ] ℂ :=
  let u : Op (Bits Λ) →ₗ[ℂ] ℂ := {
    toFun := fun P => P s s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  u.mkContinuous 1 (fun E => by rw [one_mul];exact entry_le_norm E _ _)

lemma measured_diff {Y' : ℂ → Region d → Op (Bits Λ)} (p : ℝ) (s : Bits Λ)
    (i : DifferentiableAt ℂ (fun z => Y' z A) w) :
    DifferentiableAt ℂ (fun z => measured p (Y' z) A s) w := by
  simp only [measured_eq]
  exact ((extract s).differentiableAt.comp w i).const_mul _

end Gibbs.Open3
