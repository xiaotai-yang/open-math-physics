import JointAreaLaws.Conditioning.Optimize

/-! Treating arbitrary finite mixtures of exterior fields as a classical register and summing their partition functions exactly. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch Cells
variable {I J A B T X Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def collective (E : I → Energy A) : Energy (I × A) where
  U := Decode.block fun i => (E i).U
  unit := by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,Decode.block_star,Decode.block_mul]
    simp only [Energy.U_mul_star,Decode.block_one]
  E x := (E x.1).E x.2

theorem collective_mat (E : I → Energy A) :
    (collective E).mat = Decode.block (fun i => (E i).mat) := by
  rw [Energy.mat,collective]
  change Decode.block (fun i => (E i).U) * diagonal (fun p : I × A => ((E p.1).E p.2:ℂ)) * _ = _
  rw [← Decode.block_diag (fun i a => ((E i).E a:ℂ)),Decode.block_star,
    Decode.block_mul,Decode.block_mul];rfl

theorem collective_Z (E : I → Energy A) : (collective E).Z = ∑ i,(E i).Z := by
  rw [Energy.Z,Fintype.sum_prod_type];rfl

theorem block_sum [Nonempty A] [Nonempty I] {F : I → Op A} (h : ∀ i,(F i).IsHermitian) :
    exp (pressure (Decode.block F)) = ∑ i,exp (pressure (F i)) := by
  let E i := Energy.ofHermitian _ (h i)
  have he : (fun i => (E i).mat) = F := funext fun i => Energy.ofHermitian_mat _ _
  have ht (i) : pressure (F i) = log (E i).Z := (as_energy _).symm
  have hu : Decode.block F = (collective E).mat := by rw [collective_mat,he]
  rw [hu,logZ,exp_log (Energy.Z_pos _),collective_Z]
  exact sum_congr rfl fun i _ => by rw [ht,exp_log (Energy.Z_pos _)]

def collect (e : X ≃ I × A) (F : I → Op (A × T)) :=
  renameOp ((prodCongr e (Equiv.refl T)).trans (prodAssoc I A T)) (Decode.block F)

theorem collect_entry (e : X ≃ I × A) (F : I → Op (A × T)) (x y : X) (t u : T) :
    collect e F (x,t) (y,u) =
      if (e x).1 = (e y).1 then F (e x).1 ((e x).2,t) ((e y).2,u) else 0 := rfl

theorem collect_h (e : X ≃ I × A) {F : I → Op (A × T)} (h : ∀ i,(F i).IsHermitian) :
    (collect e F).IsHermitian := embed_hermitian _ (Decode.block_hermitian h)

theorem collect_sum [Nonempty A] [Nonempty I] [Nonempty T] (e : X ≃ I × A)
    {F : I → Op (A × T)} (h : ∀ i,(F i).IsHermitian) :
    exp (pressure (collect e F)) = ∑ i,exp (pressure (F i)) := by
  rw [collect,pressure_rename (Decode.block_hermitian h),block_sum h]

def tagged (e : X ≃ I × A) (B : Type) : X × B ≃ I × (A × B) :=
  (prodCongr e (Equiv.refl B)).trans (prodAssoc I A B)

theorem shared_collect (e : X ≃ I × A) (F : I → Op (A × T)) (K : Op (B × T)) :
    shared (collect e F) K = collect (tagged e B) (fun i => shared (F i) K) := by
  ext ⟨⟨x,b⟩,t⟩ ⟨⟨y,c⟩,u⟩
  simp only [collect_entry,shared,placeL,placeR,onFactor_apply,submatrix_apply,move,tagged,
    Equiv.trans_apply,prodAssoc_apply,prodAssoc_symm_apply,prodCongr_apply,Prod.map_apply,
    refl_apply,prodComm_apply,kroneckerMap_apply,Matrix.add_apply,one_apply,mul_ite,
    mul_zero,mul_one]
  have he : x = y ↔ (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 := e.injective.eq_iff.symm.trans Prod.ext_iff
  split_ifs <;> simp_all

theorem couple_collect (e : X ≃ I × A) (F : I → Op (A × T)) (U : Op T) :
    couple (collect e F) U = collect e (fun i => couple (F i) U) := by
  ext ⟨x,t⟩ ⟨y,u⟩
  simp only [collect_entry,couple,right_eq,kroneckerMap_apply,Matrix.add_apply,one_apply,ite_mul,
    one_mul,zero_mul,← e.injective.eq_iff (a := x) (b := y),Prod.ext_iff]
  split_ifs <;> simp_all


end JointAreaLaws.Conditioning
