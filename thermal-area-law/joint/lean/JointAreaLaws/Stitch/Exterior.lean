import JointAreaLaws.Stitch.Compatible

/-! Applying the thermal reference bound to a window with arbitrary exterior energies. -/
noncomputable section
namespace JointAreaLaws.Stitch
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X Y : Type} {k u : ℕ} {W : Fin k → Type}

def regroup (A B X Y : Type) (W : Fin k → Type) :
    Space (A × X) (B × Y) W ≃ (A × B) × Space X Y W where
  toFun z := ((z.1.1.1,z.1.2.1),(z.1.1.2,z.1.2.2),z.2)
  invFun z := (((z.1.1,z.2.1.1),(z.1.2,z.2.1.2)),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)] {b : ℝ}

def center (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :=
  (renameOp (regroup A B X Y W)).comp (Cells.rightOp (A × B) (Space X Y W))

theorem center_link (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Op (Space X Y W)} (h : Net.Link M) : Net.Link (center A B M) := by
  obtain ⟨Q,j,hl,hr,hm,h₀,he⟩ := h
  let P : Net (A × X) (B × Y) W Bool :=
    ⟨fun s => Cells.rightOp A X (Q.left s),fun s => Cells.rightOp B Y (Q.right s),Q.mid⟩
  have ht (s) : P.term s = center A B (Q.term s) := by
    ext ⟨⟨⟨a,x⟩,b,y⟩,z⟩ ⟨⟨⟨a',x'⟩,b',y'⟩,z'⟩
    simp only [P,Net.term,word,Cells.right_eq,of_apply,kroneckerMap_apply,center,
      StarAlgHom.comp_apply,relabel_entry,regroup,coe_fn_mk]
    rw [← one_kronecker_one (m := A) (n := B),kroneckerMap_apply];ring
  exact ⟨P,j,fun s => (embed_norm (Cells.rightOp _ _) _).trans (hl s),
    fun s => (embed_norm (Cells.rightOp _ _) _).trans (hr s),hm,
    by rw [ht,h₀,map_one],by rw [ht,he]⟩

theorem center_local (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Op (Space X Y W)} (h : Net.LocalSum M b) : Net.LocalSum (center A B M) b := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | single hx c => rw [map_smul];exact .single (center_link _ _ hx) _
  | add _ _ ih ik => rw [map_add];exact .add ih ik
  | mono _ h ih => exact .mono ih h

def whole (L : Op (A × X)) (R : Op (B × Y)) (M : Op (Space X Y W)) :=
  total (extend A (fstView X Y W) L) (extend B (sndView X Y W) R) M

def ends (L : Op (A × X)) (R : Op (B × Y)) : Op (Space (A × X) (B × Y) W) :=
  leftOp _ _ (leftOp _ _ L + Cells.rightOp _ _ R)

variable (L : Op (A × X)) (R : Op (B × Y)) (M : Op (Space X Y W))

theorem whole_eq :
    renameOp (regroup A B X Y W) (whole L R M) = ends L R + center A B M := by
  rw [whole,total,map_add,map_add,ends,map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  all_goals
    ext ⟨⟨⟨a,x⟩,b,y⟩,z⟩ ⟨⟨⟨a',x'⟩,b',y'⟩,z'⟩
    simp only [placeL,placeR,extend,Cells.left_eq,Cells.right_eq,onFactor_apply,submatrix_apply,
      Prod.swap,relabel_entry,move,prodAssoc_apply,prodCongr_apply,prodComm_apply,prodAssoc_symm_apply,
      Prod.map_apply,Equiv.refl_apply,Equiv.trans_apply,kroneckerMap_apply,regroup,fstView,sndView,
      Equiv.coe_fn_mk]
    simp only [one_apply,Prod.mk.injEq,mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,
      ← ite_and,and_comm,and_assoc]

variable [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Y] [∀ i,Nonempty (W i)]

theorem ends_eq (D : Energy (A × X)) (G : Energy (B × Y)) :
    ends (W := W) D.mat G.mat = (Net.exterior W D G).mat := by
  rw [ends,Cells.right_eq,Cells.left_eq,Cells.left_eq,Net.exterior_mat];rfl

theorem reference (E : Energy ((A × B) × Space X Y W))
    (he : E.mat = whole L R M) (hl : L.IsHermitian) (hr : R.IsHermitian)
    (hs : Net.LocalSum M b) (hc : ‖M‖ ≤ b) (hu : 0 < u) (hk : k = 8*u) :
    ∃ (D : Energy (A × X)) (G : Energy (B × Y)),
    0 ≤ whole (L-D.mat) (R-G.mat) M ∧
    log D.Z + log G.Z ≤ log E.Z +
      (5*log (Fintype.card (Layer W)) + 2*log 16 + 4*b/u/u) := by
  let F := E.relabel (regroup A B X Y W)
  have hF : F.mat = ends L R + center A B M := by
    rw [show F = _ from rfl,Energy.relabel_mat,he];exact whole_eq _ _ _
  have ht : Net.LayerCost F b := by
    refine ⟨Energy.ofHermitian _ hl,Energy.ofHermitian _ hr,?_⟩
    rw [← ends_eq,Energy.ofHermitian_mat,Energy.ofHermitian_mat,hF,add_sub_cancel_left]
    exact ⟨center_local _ _ hs,(embed_norm _ _).trans hc⟩
  obtain ⟨D,G,hDG,hz⟩ := ht.reference hu hk
  refine ⟨D,G,?_,?_⟩
  · have hh : renameOp (regroup A B X Y W) (whole (L-D.mat) (R-G.mat) M) =
        F.mat - (Net.exterior W D G).mat := by
      rw [whole_eq,hF,← ends_eq]
      simp only [ends,map_add,map_sub];abel
    have hp := sub_nonneg.mpr hDG
    rw [← hh] at hp
    have he' := ren_le hp (regroup A B X Y W).symm
    rwa [map_zero,Cells.ren_cancel] at he'
  have hx : F.Z = E.Z := Energy.relabel_Z _ _
  rw [Net.exterior,Energy.pair_Z,Energy.pair_Z,zeroEnergy_Z,log_mul (mul_pos D.Z_pos G.Z_pos).ne'
    (by positivity),log_mul D.Z_pos.ne' G.Z_pos.ne',hx] at hz
  linarith [log_nonneg (show (1:ℝ) ≤ Fintype.card (Layer W) by exact_mod_cast Fintype.card_pos (α := Layer W))]


end JointAreaLaws.Stitch
