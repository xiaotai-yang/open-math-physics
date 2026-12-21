import JointAreaLaws.Layers.Trim

/-! Overlay independent spin systems on a common square. The local dimensions multiply at each site. The full-space relabelling is a product of the site bijections. -/
noncomputable section
namespace JointAreaLaws.Layers
open Real Finset Gibbs Matrix CkgGap Equiv Plane Cells Overlap
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {w : ℕ} {b c : ℝ}

abbrev Pixel (w : ℕ) := Site (Plan.squareSide w)
abbrev Area (w : ℕ) := Finset (Pixel w)

structure Sheet (w : ℕ) where
  d : ℕ
  spin : Pixel w → ℕ
  bound : ∀ z, spin z + 1 ≤ d

namespace Sheet
variable (A B : Sheet w)
def box (A : Sheet w) : Box 2 A.d := ⟨Plan.squareSide w,A.spin,A.bound⟩
abbrev Conf (A : Sheet w) := A.box.Config

def join (A B : Sheet w) : Sheet w where
  d := A.d * B.d
  spin z := (A.spin z+1)*(B.spin z+1)-1
  bound z := (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).trans_le
    (Nat.mul_le_mul (A.bound z) (B.bound z))

theorem dimension (z : Pixel w) :
    (A.join B).spin z + 1 = (A.spin z+1)*(B.spin z+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

def digit (z : Pixel w) :
    (Fin (A.spin z+1) × Fin (B.spin z+1)) ≃ Fin ((A.join B).spin z+1) :=
  finProdFinEquiv.trans (finCongr (A.dimension B z).symm)

def pack : A.Conf × B.Conf ≃ (A.join B).Conf where
  toFun x z := digit A B z (x.1 z,x.2 z)
  invFun y := (fun z => ((digit A B z).symm (y z)).1,fun z => ((digit A B z).symm (y z)).2)
  left_inv _ := Prod.ext (funext fun z => congrArg Prod.fst ((digit A B z).symm_apply_apply _))
    (funext fun z => congrArg Prod.snd ((digit A B z).symm_apply_apply _))
  right_inv _ := funext fun z => (digit A B z).apply_symm_apply _

theorem agree (Z : Area w) (x y : A.Conf × B.Conf) :
    (A.join B).box.Agree Z (A.pack B x) (A.pack B y) ↔
      A.box.Agree Z x.1 y.1 ∧ B.box.Agree Z x.2 y.2 := by
  have he (z) : A.pack B x z = A.pack B y z ↔ x.1 z = y.1 z ∧ x.2 z = y.2 z :=
    (digit A B z).injective.eq_iff.trans Prod.ext_iff
  simp only [Box.Agree,he,forall_and];rfl

theorem support_join {Z : Area w} {L : Op A.Conf} {M : Op B.Conf}
    (hl : A.box.Supported Z L) (hm : B.box.Supported Z M) :
    (A.join B).box.Supported Z (renameOp (A.pack B).symm (L ⊗ₖ M)) := by
  have hx : Acts (Λ := A.box) (Equiv.refl _) Z L := hl
  have hy : Acts (Λ := B.box) (Equiv.refl _) Z M := hm
  apply by_entry
  · intro x y u v h₁ h₂ h₃ h₄
    rw [agree] at h₁ h₂ h₃ h₄
    rw [kroneckerMap_apply,kroneckerMap_apply]
    exact congrArg₂ (· * ·)
      (hx.stable (x := x.1) (y := y.1) (x' := u.1) (y' := v.1) h₁.1 h₂.1 h₃.1 h₄.1)
      (hy.stable (x := x.2) (y := y.2) (x' := u.2) (y' := v.2) h₁.2 h₂.2 h₃.2 h₄.2)
  intro x y h
  rw [agree,not_and_or] at h
  rw [kroneckerMap_apply]
  rcases h with h|h
  · rw [hx.zero_off (x := x.1) (y := y.1) h,zero_mul]
  rw [hy.zero_off (x := x.2) (y := y.2) h,mul_zero]

end Sheet


end JointAreaLaws.Layers
