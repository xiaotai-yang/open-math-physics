import Gibbs.Small.Insertion
import Gibbs.Small.Weight
import Gibbs.Locality.Supported

/-!
# An estimate for the derivative of the sliding test
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Weak
variable {d : ℕ} {Λ X Y : Region d} {D V : Interaction d}
variable {A B H : Op (Bits Λ)} {M t : ℝ}

def Bracket (Λ : Region d) (V : Interaction d) (B : Op (Bits Λ)) (Z : Region d) :=
  B * term Λ V Z - term Λ V Z * B

lemma resolve (D : Interaction d) (h : Supported Y B) :
    -total Λ D * B - B * -total Λ D = ∑ Z ∈ touching Λ Y, Bracket Λ D B Z := by
  simp only [total, neg_mul, mul_neg, neg_sub_neg, Finset.mul_sum, Finset.sum_mul,
    ← sum_sub_distrib]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro Z hz hn
  have z := (mem_supports.mp hz).2
  have u : Disjoint Z Y := by simpa [touching,hz] using hn
  have c : Central Z B := fun x hx => h.off x (disjoint_left.mp u hx)
  change B * term Λ D Z - term Λ D Z * B = 0
  rw [term_eq z, (c.commutes z _).eq, sub_self]

lemma bracket_support (D : Interaction d) (h : Supported Y B) {Z : Region d} (z : Z ⊆ Λ) :
    Supported (Y ∪ Z) (Bracket Λ D B Z) := by
  rw [Bracket, term_eq z]
  have k := Supported.of_local z (D Z)
  refine (h.product k).sub ?_
  rw [union_comm]
  exact k.product h

lemma bracket_norm (D : Interaction d) (B : Op (Bits Λ)) (Z : Region d) :
    ‖Bracket Λ D B Z‖ ≤ 2 * ‖B‖ * ‖D Z‖ := by
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
  rw [mul_comm ‖term Λ D Z‖, ← two_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (term_bound Λ D Z) (by positivity)

/-- A provisional estimate, uniform over supports and times in [0,1]. -/
def Limit (H : Op (Bits Λ)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ X Y : Region d, X ⊆ Λ → Y ⊆ Λ → ∀ A B : Op (Bits Λ),
    Supported X A → Supported Y B → ∀ t ∈ Set.Icc (0:ℝ) 1,
    ‖slide H A B t‖ ≤ M * fee X * ‖A‖ * weight Y t * ‖B‖

theorem Limit.bracket (l : Limit (-total Λ D) M) (w : Light Λ D)
    (u : X ⊆ Λ) (v : Y ⊆ Λ) (a : Supported X A) (b : Supported Y B)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖slide (-total Λ D) A (-total Λ D * B - B * -total Λ D) t‖ ≤
      M * fee X * ‖A‖ * weight Y t * (2 * ‖B‖) * (allowance * Y.card) := by
  let C := M * fee X * ‖A‖ * weight Y t * (2 * ‖B‖)
  have p := l.1
  have px := fee_pos X
  have py := weight_pos Y t
  have hc : 0 ≤ C := by unfold C; positivity
  rw [resolve D b]
  simp only [slide, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (w Y v) hc))
  rw [Finset.mul_sum]
  refine sum_le_sum fun Z hz => ?_
  have z := (mem_supports.mp (mem_filter.mp hz).1).2
  apply (l.2 X (Y ∪ Z) u (union_subset v z) A (Bracket Λ D B Z) a
    (bracket_support D b z) t ht).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (weight_union Y Z ht)
    (by positivity : 0 ≤ M * fee X * ‖A‖)) (bracket_norm D B Z)
    (norm_nonneg _) (by have := weight_pos Z 1; positivity)).trans
  exact le_of_eq (by ring)

end Gibbs.Weak
