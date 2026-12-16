import Gibbs.Rotation.Changes

/-! # Each cross term sees only a single enlarged test region -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma first_local (l : Local D (wide_sub : wide Λ z p ⊆ Λ) B) (j : Local D i A)
    (w : ¬Disjoint I (wide Λ z p)) :
    Local D (hood_sub : hood Λ I (6*z) ⊆ Λ) (first B A) := by
  obtain ⟨x,e,f⟩ := not_disjoint_iff.mp w
  have m : wide Λ z p ⊆ hood Λ I (6*z) := fun y g =>
    mem_hood.mpr ⟨wide_sub g,x,e,wide_small _ f _ g⟩
  have h := l.up m hood_sub
  have a := j.up (sub_hood i : I ⊆ hood Λ I (6*z)) hood_sub
  obtain ⟨U,u⟩ := h.mul a
  obtain ⟨V,v⟩ := a.mul h
  exact ⟨U-V,by rw [map_sub,u,v];rfl⟩

def cost (d M : ℕ) := 4+4*(count d (M+12):ℝ)

lemma cross (h : Run D Λ z b δ P U) (g : Turn B V δ)
    (l : Local D (wide_sub : wide Λ z p ⊆ Λ) B) (j : Local D i A)
    (w : ¬Disjoint I (wide Λ z p)) (x : 0 < z) (k : Small I (M*z)) :
    ‖act U (act V A - A) - first B A‖ ≤ cost d M * δ^2 * ‖A‖ := by
  have c := first_local l j w
  have b' : Small (hood Λ I (6*z)) ((M+12)*z) := by
    intro u t v s
    exact (small_hood k Λ (6*z) u t v s).mono (by rw [add_mul];omega)
  have a := h.changes c x b' g.nonneg
  have r := g.nonneg
  apply (norm_sub_le_norm_sub_add_norm_sub _ (act U (first B A)) _).trans
  rw [← act_sub,act_norm h.unit]
  apply (add_le_add (g.law A) a).trans
  have e := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (first_norm g.coeff A) (show 0 ≤ 2*δ by positivity))
    (Nat.cast_nonneg (count d (M+12)))
  unfold cost
  nlinarith only [e]

end Rotation
end Gibbs
