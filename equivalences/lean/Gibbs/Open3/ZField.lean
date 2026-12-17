import Gibbs.Open3.Indicators
import Gibbs.Open3.Characters

/-! # Z fields on retained edge sites -/
noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y E F : Region d} {x : Site d}
  {V D : Interaction d} {K J : ℝ}

variable {t : Site d → ℂ}

lemma z_form (x : Site d) (b : ℂ) :
    b • spin x 2 = diagonal (fun s => b * phase s x) := by
  ext s t : 1
  rw [Matrix.smul_apply,smul_eq_mul,diagonal_apply,phase_local (mem_singleton_self x)]
  change b * pauli 2 (readBit x s) (readBit x t) = _
  simp only [pauli,of_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,
    if_false,EmbeddingLike.apply_eq_iff_eq]
  split <;> simp [readBit]

lemma field_diagonal : Diagonal (field E 2 t) :=
  make_diagonal fun _ => ⟨_,z_form _ _⟩

lemma field_off (h : Disjoint E X) (β : ℂ) :
    field E 2 (fun _ => β) X = 0 := by
  rw [field,Assembly.make,Finset.sum_apply]
  exact sum_eq_zero fun i _ => Assembly.away (fun e : X = {i.val} => disjoint_left.mp h i.property
    (by rw [e]; exact mem_singleton_self _)) _

lemma one_z (x : Site d) (Λ : Region d) (β : ℂ) :
    total Λ (Assembly.single {x} (β • spin x 2)) =
      diagonal fun s => if x ∈ Λ then β * phase s x else 0 := by
  by_cases j : x ∈ Λ
  · have i := singleton_subset_iff.mpr j
    rw [Assembly.inside i (singleton_nonempty _),z_form,localOp_diagonal]
    congr 1
    funext s
    rw [if_pos j,phase_local j,phase_local (mem_singleton_self x)]
    rfl
  rw [Assembly.outside (mt singleton_subset_iff.mp j)]
  simp [j,diagonal_zero]

theorem cut_z (Λ E : Region d) (t : Site d → ℂ) :
    total Λ (field E 2 t) =
      diagonal fun s => ∑ x ∈ E ∩ Λ, t x * phase s x := by
  rw [field,Assembly.decompose]
  have l := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun x (_ : x ∈ (univ : Finset E)) => one_z x Λ (t x))
  rw [l,sum_diagonal]
  congr 1
  funext s
  have p : (∑ x : E, if x.val ∈ Λ then t x * phase s x else 0) =
      (∑ x ∈ E, if x ∈ Λ then t x * phase s x else 0) :=
    (sum_subtype E (fun _ => Iff.rfl) (fun x => if x ∈ Λ then t x * phase s x else 0)).symm
  rw [p,← sum_filter]
  exact sum_congr (by ext;simp) (fun _ _ => rfl)

def moment (E : Region d) (s : Bits Λ) := ∑ x ∈ E, phase s x

lemma const_z (Λ E : Region d) (β : ℂ) :
    total Λ (field E 2 (fun _ => β)) = diagonal fun s => β * moment (E ∩ Λ) s := by
  rw [cut_z]
  simp only [moment,mul_sum]

end Gibbs.Open3
