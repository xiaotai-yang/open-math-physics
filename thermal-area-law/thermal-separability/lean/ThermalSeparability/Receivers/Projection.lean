import ThermalSeparability.Receivers.Monogamy

/-!
Applying different coordinate projections to one reference. Each
pulled-back test has the same two norm bounds and the same upper bound
on all product states.
-/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W A B C D U V : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [Fintype U] [Fintype V]
  [DecidableEq R] [DecidableEq W] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq U] [DecidableEq V]

def leftPerm (W : Type) (e : A × B ≃ R) : (A × W) × B ≃ R × W :=
  (outerEquiv A W B).trans (e.prodCongr (Equiv.refl _))

def readL (W : Type) (e : A × B ≃ R) : Op (R × W) →ₗ[ℝ] Op (A × W) where
  toFun X := Matrix.of fun i j => ∑ k : B, X (e (i.1,k),i.2) (e (j.1,k),j.2)
  map_add' X Y := by ext; simp [sum_add_distrib]
  map_smul' r X := by ext; simp [Finset.smul_sum]

omit [Fintype W] [Fintype A] [Fintype R] [DecidableEq W]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] in
theorem readL_apply (e : A × B ≃ R) (X : Op (R × W)) (i j : A × W) :
    readL W e X i j = ∑ k, X (e (i.1,k),i.2) (e (j.1,k),j.2) := rfl

def partL (ρ : State (R × W)) (e : A × B ≃ R) :=
  left (ρ.relabel (leftPerm W e))

theorem partL_mat (ρ : State (R × W)) (e : A × B ≃ R) :
    (partL ρ e).mat = readL W e ρ.mat := by
  rw [partL,left_mat,State.relabel_mat]
  rfl

omit [Fintype W] [Fintype A] [Fintype R] [DecidableEq W]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] in
theorem readL_eq (e : A × B ≃ R) (X : Op (R × W)) :
    readL W e X = restrictTo (leftPerm W e) X := rfl

abbrev upload (W : Type) [Fintype W] [DecidableEq W] (e : A × B ≃ R) :=
  includeAt (leftPerm W e)

theorem readL_pairing (e : A × B ≃ R) (X : Op (R × W)) (M : Op (A × W)) :
    trace (readL W e X * M) = trace (X * upload W e M) := by
  rw [readL_eq,restrict_pair]

theorem upload_apply (e : A × B ≃ R) (M : Op (A × W)) (i j : R × W) :
    upload W e M i j = M ((e.symm i.1).1,i.2) ((e.symm j.1).1,j.2) *
        (if (e.symm i.1).2 = (e.symm j.1).2 then 1 else 0) := by
  simp only [upload,includeAt,onFactor_apply,submatrix_apply,kroneckerMap_apply,Matrix.one_apply]
  rfl

theorem upload_admissible (e : A × B ≃ R) {M : Op (A × W)} (hm : Admissible M) :
    Admissible (upload W e M) := by
  refine ⟨embed_hermitian _ hm.1,(embed_norm _ _).trans hm.2.1,?_⟩
  have he : ptRight (upload W e M) = upload W e (ptRight M) := by
    ext i j : 1
    simp only [ptRight,of_apply,upload_apply]
  rw [←op_transpose (pt _), ←pt_eq,he]
  exact (embed_norm _ _).trans (pt_preserves hm).2.1

theorem upload_product (e : A × B ≃ R) (α : State R) (β : State W) :
    readL W e (α.prod β).mat = ((left (α.relabel e)).prod β).mat := by
  rw [State.prod_mat,State.prod_mat,left_mat,State.relabel_mat]
  ext i j : 1
  simp only [readL_apply,matPtrace2,submatrix_apply,kroneckerMap_apply,Finset.sum_mul]

theorem upload_bound (e : A × B ≃ R) {M : Op (A × W)} {h : ℝ} (hh : productBound M h) :
    productBound (upload W e M) h := by
  intro α β
  rw [State.mean,← readL_pairing,upload_product]
  exact hh _ _

theorem upload_mark (e : A × B ≃ R) (M : Op (A × W)) (q h : ℝ) :
    (mark M q h).comp (readL W e) = mark (upload W e M) q h := by
  apply LinearMap.ext
  intro X
  have ht : (readL W e X).trace = X.trace := by
    rw [readL_eq,restrictTo,trace_matPtrace2,trace_relabel]
  simp only [LinearMap.comp_apply,mark,LinearMap.coe_mk,AddHom.coe_mk,readL_pairing,ht]

omit [Fintype W] [Fintype A] [Fintype R] [Fintype C] [DecidableEq W]
  [DecidableEq R] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] in
theorem reads_commute (e : A × B ≃ R) (f : C × D ≃ W) (X : Op (R × W)) :
    read A f (readL W e X) = readL C e (read R f X) := by
  ext i j : 1
  simp only [read_apply,readL_apply]
  exact sum_comm

theorem family_lift {d n : ℕ} {f : Panel A W} (hf : Family A d n f) (e : A × B ≃ R) :
    Family R d n (f.comp (readL W e)) := by
  induction hf with
  | idle => exact Family.idle
  | leaf M q h hd hm hh hq =>
    rw [upload_mark]
    exact Family.leaf _ _ _ hd (upload_admissible e hm) (upload_bound e hh) hq
  | @join U V W _ _ _ _ _ _ a n m f g _ _ ih jh =>
    have he : (plus a f g).comp (readL W e) =
        plus a (f.comp (readL U e)) (g.comp (readL V e)) := by
      apply LinearMap.ext
      intro X
      simp only [plus,LinearMap.comp_apply,LinearMap.add_apply,reads_commute]
    rw [he]
    exact Family.join a ih jh

end ThermalSeparability.Receivers
