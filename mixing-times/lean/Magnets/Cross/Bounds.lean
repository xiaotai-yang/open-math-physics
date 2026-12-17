import Magnets.Cross.Signs
import Magnets.Second.Choose

/-! # A common norm bound independent of the surrounding spin system -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

open Tiny.PairVac
namespace Cross
variable {aux : Bool → Λ} {o : Two → Λ} {α β : Axis} {t₁ t₂ : Bool}

open Dress

lemma dot_star (i j : Λ) : (Lee.dot i j)ᴴ = Lee.dot i j := by
  nth_rw 2 [dot_symm i j]
  simp only [Lee.dot,conjTranspose_sum,conjTranspose_mul,(onsite_hermitian _ _).eq]

lemma force_star (o : Two → Λ) (aux : Bool → Λ) (h : ℝ) :
    (force o aux h).IsHermitian := by
  simp only [IsHermitian,force,spokes,conjTranspose_smul,conjTranspose_add,dot_star,
    Complex.star_def,Complex.conj_ofReal]

lemma induced_star (o : Two → Λ) (h : ℝ) : (induced o h).IsHermitian := by
  simp [IsHermitian,induced,effect,through,sides,dot_star]

lemma force_real (o : Two → Λ) (aux : Bool → Λ) (h : ℝ) : Lee.Plain (force o aux h) :=
  (((Lee.plain_dot _ _).add (Lee.plain_dot _ _)).add
    ((Lee.plain_dot _ _).add (Lee.plain_dot _ _))).scale _

lemma force_bound (o : Two → Λ) (aux : Bool → Λ) (h : ℝ) :
    ‖force o aux h‖ ≤ |h| * 12 := by
  rw [force,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (norm_plus (norm_plus (dot_bound _ _) (dot_bound _ _))
    (norm_plus (dot_bound _ _) (dot_bound _ _))).trans (by norm_num)

lemma induced_bound (o : Two → Λ) (h : ℝ) : ‖induced o h‖ ≤ h^2*48 := by
  rw [induced,norm_scale (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have u : ‖through o‖ ≤ 6 := (norm_plus (dot_bound _ _) (dot_bound _ _)).trans (by norm_num)
  have v : ‖sides o‖ ≤ 12 := (norm_minus (norm_plus (dot_bound _ _) (dot_bound _ _))
    (norm_plus (dot_bound _ _) (dot_bound _ _))).trans (by norm_num)
  have s : ‖(-12:ℂ) • (1:Op (Bits Λ))‖ ≤ 12 := by rw [norm_smul];norm_num
  refine (norm_plus s ?_).trans (show (12:ℝ)+36 ≤ 48 by norm_num)
  rw [norm_smul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left (norm_minus u v) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by norm_num)

def bound (h : ℝ) := |h| * 12 + h^2 * 48
lemma bound_nn (h : ℝ) : 0 ≤ bound h := by unfold bound;positivity

lemma data (p : Pair aux P) (g : ∀ i, far aux (o i)) (h : ℝ) :
    Second.Data P (force o aux h) (induced o h) (bound h) := by
  refine ⟨p.proj,force_star ..,induced_star ..,p.real,force_real _ _ _,?_,interaction p g h,
    (force_bound ..).trans (le_add_of_nonneg_right (by positivity)),
    (induced_bound ..).trans (le_add_of_nonneg_left (by positivity))⟩
  rw [force,Matrix.mul_smul,Matrix.smul_mul,p.first_all g,smul_zero]

end Cross
end Chiral
end Magnets
