import JointAreaLaws.Search.Directions

/-! Two independent, spatially separated window potentials on the product register. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells
variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

abbrev Axis (X Y : Type) := Dir X ⊕ Dir Y
def combine (M : Op X) (N : Op Y) := leftOp X Y M + rightOp X Y N

def two (x : X) (y : Y) : Mesh (Axis X Y) (X × Y) where
  gen := Sum.elim (fun i => leftOp X Y ((basic x).gen i)) (fun i => rightOp X Y ((basic y).gen i))
  herm := by
    rintro (i|i)
    · exact embed_hermitian (leftOp X Y) ((basic x).herm i)
    exact embed_hermitian (rightOp X Y) ((basic y).herm i)
  unit := by
    rintro (i|i)
    · exact (embed_norm (leftOp X Y) _).trans ((basic x).unit i)
    exact (embed_norm (rightOp X Y) _).trans ((basic y).unit i)
  pin := (x,y)
  zero := by
    rintro (i|i)
    · change leftOp X Y ((basic x).gen i) (x,y) (x,y) = _
      rw [left_eq,kroneckerMap_apply,one_apply_eq,mul_one];exact (basic x).zero i
    change rightOp X Y ((basic y).gen i) (x,y) (x,y) = _
    rw [right_eq,kroneckerMap_apply,one_apply_eq,one_mul];exact (basic y).zero i

theorem two_point (x : X) (y : Y) (h : ℝ) (v : Counts (Axis X Y)) :
    (two x y).point h v =
      combine ((basic x).point h (v ∘ Sum.inl)) ((basic y).point h (v ∘ Sum.inr)) := by
  rw [Mesh.point,Fintype.sum_sum_type,combine,Mesh.point,Mesh.point,map_sum,map_sum]
  simp only [two,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,map_smul]

omit [Nonempty X] [Nonempty Y] in
theorem anchors_left (M : Op X) (N : Op Y) (y : Y) (hy : N y y = 0) (i j : X) :
    combine M N (i,y) (j,y) = M i j := by
  rw [combine,left_eq,right_eq,Matrix.add_apply,kroneckerMap_apply,kroneckerMap_apply,hy,
    one_apply_eq,mul_one,mul_zero,add_zero]

omit [Nonempty X] [Nonempty Y] in
theorem anchors_right (M : Op X) (N : Op Y) (x : X) (hx : M x x = 0) (i j : Y) :
    combine M N (x,i) (x,j) = N i j := by
  rw [combine,left_eq,right_eq,Matrix.add_apply,kroneckerMap_apply,kroneckerMap_apply,hx,
    one_apply_eq,one_mul,zero_mul,zero_add]

theorem represent (M : Op X) (N : Op Y) (x : X) (y : Y) (hm : M.IsHermitian) (hn : N.IsHermitian)
    (hM : M x x = 0) (hN : N y y = 0) :
    (two x y).Represents (combine M N) := by
  intro h v
  let U := M-(basic x).point h (v ∘ Sum.inl)
  let V := N-(basic y).point h (v ∘ Sum.inr)
  have hu : U.IsHermitian := hm.sub ((basic x).hermitian _ _)
  have hv : V.IsHermitian := hn.sub ((basic y).hermitian _ _)
  have ha : U x x = 0 := by
    unfold U;rw [Matrix.sub_apply,hM,show (basic x).point h (v ∘ Sum.inl) x x = 0 from
      (basic x).anchor _ _,sub_zero]
  have hb : V y y = 0 := by
    unfold V;rw [Matrix.sub_apply,hN,show (basic y).point h (v ∘ Sum.inr) y y = 0 from
      (basic y).anchor _ _,sub_zero]
  have he : combine M N - (two x y).point h v = combine U V := by
    rw [two_point];unfold U V combine;rw [map_sub,map_sub];abel
  rw [he]
  refine ⟨Sum.elim (fun i => 2*(coeff U i).re) (fun i => 2*(coeff V i).re),?_,?_⟩
  · rintro (i|i)
    · apply (coeff_bound U i).trans
      rw [← anchors_left U V y hb]
      exact mul_le_mul_of_nonneg_left (entry_le_norm _ _ _) (by norm_num)
    apply (coeff_bound V i).trans
    rw [← anchors_right U V x ha]
    exact mul_le_mul_of_nonneg_left (entry_le_norm _ _ _) (by norm_num)
  rw [Fintype.sum_sum_type]
  simp only [two,Sum.elim_inl,Sum.elim_inr,← map_smul,← map_sum,basic_sum x U hu ha,basic_sum y V hv hb]
  rfl

omit [Nonempty X] [Nonempty Y] in
theorem norm_combine (M : Op X) (N : Op Y) : ‖combine M N‖ ≤ ‖M‖+‖N‖ :=
  (norm_add_le _ _).trans (add_le_add (embed_norm _ _) (embed_norm _ _))

theorem card_axis (X Y : Type) [Fintype X] [Fintype Y] :
    Fintype.card (Axis X Y) = Fintype.card X ^ 2 * 4 + Fintype.card Y ^ 2 * 4 := by
  simp [Axis,Dir,Phase];ring


end JointAreaLaws.Search
