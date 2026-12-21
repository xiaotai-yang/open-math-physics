import JointAreaLaws.Packing.Inject

/-! Matching each of the six interaction types with its circuit placement. The external bond is used only for a genuine successor. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Lower Segment Stitch Cells Field
variable {k m : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    {V : Family A k m} {j : Fin m} {w : Fin 3}

namespace confined

theorem within_group (h : confined (6*j.val+2*w.val) V) :
    inner A k j w (piece V j w) = full V := by
  rw [h.on_site (j := j) (by omega) (by omega)]
  have he (v : Fin 3) (hv : v ≠ w) : piece V j v = 1 := h.absent (by omega)
  have hl (X : Op (Reg A k)) : inner A k j 0 X = factor j _ (1 ⊗ₖ (X ⊗ₖ (1:Op (Reg A k)))) := by
    change factor j _ (rightOp _ _ (leftOp _ _ X)) = _
    rw [right_eq,left_eq]
  have hr (X : Op (Reg A k)) : inner A k j 2 X = factor j _ (1 ⊗ₖ ((1:Op (Reg A k)) ⊗ₖ X)) := by
    change factor j _ (rightOp _ _ (rightOp _ _ X)) = _
    rw [right_eq,right_eq]
  fin_cases w
  · rw [bundle,he 1 (by decide),he 2 (by decide)];exact hl _
  · rw [bundle,he 0 (by decide),he 2 (by decide),one_kronecker_one];rfl
  rw [bundle,he 1 (by decide),he 0 (by decide)];exact hr _

theorem at_west (h : confined (6*j.val+1) V) :
    west A k j (towardsWest V j) = full V := by
  rw [towardsWest,west_pair,h.on_site (j := j) (by omega) (by omega),bundle]
  have he : piece V j 2 = 1 := h.absent (by norm_num;omega)
  rw [he,h.after (j := j) (w := 1) (by norm_num;omega) (by decide),
    h.before (j := j) (w := 0) (by norm_num;omega) (by decide)]

theorem at_east (h : confined (6*j.val+3) V) :
    east A k j (towardsEast V j) = full V := by
  rw [towardsEast,east_pair,h.on_site (j := j) (by omega) (by omega),bundle]
  have he : piece V j 0 = 1 := h.absent (by norm_num;omega)
  rw [he,h.before (j := j) (w := 1) (by norm_num;omega) (by decide),h.reversed_after (by omega)]

theorem at_edge (h : confined (6*j.val+5) V) (hl : j.val+1 < m) :
    across A k j (bridge V j) = full V := by
  have hn : (finRotate m j).val = j.val+1 := (Fold.rotate_mod j).trans (Nat.mod_eq_of_lt hl)
  rw [bridge,across_pair,full]
  congr 1
  funext i
  have he : piece V i 1 = 1 := h.absent (by norm_num;omega)
  have hw : piece V i 0 =
      if i=finRotate m j then onFactor (front A k) (V (finRotate m j) 0 0) else 1 := by
    split
    · rename_i e;subst i;exact h.after (by norm_num;omega) (by decide)
    exact h.absent (by norm_num;omega)
  have hh : piece V i 2 =
      if i=j then onFactor (front A k) (V j 2 (Fin.last _)) else 1 := by
    split
    · rename_i e;subst i;exact h.reversed_before (by omega)
    exact h.absent (by norm_num;omega)
  rw [bundle,he,hw,hh]

end confined

theorem physical_unit {d p R : ℕ} (Λ : Box 1 d) (u : Input.Pairing d p)
    (h : Shape R k Λ.length m) (Z : Λ.Region) :
    onFactor (layout Λ h) (Input.unit Z u) = full (family Λ u (Input.sites Z) R k m) :=
  lift_unit Λ u h Z


end JointAreaLaws.Packing
