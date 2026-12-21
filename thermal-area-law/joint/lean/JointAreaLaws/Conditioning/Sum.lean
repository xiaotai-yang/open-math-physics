import JointAreaLaws.Conditioning.Collect

/-! Summation of a classical left and right exterior through the overlap, for both the kept and the deleted group. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch Cells
variable {I J A B T X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype T] [DecidableEq T] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

def env (F : I → Op (A × Y)) := collect (Equiv.refl (I × A)) F

theorem env_entry (F : I → Op (A × Y)) (i j : I) (a b : A) (x y : Y) :
    env F ((i,a),x) ((j,b),y) = if i = j then F i (a,x) (b,y) else 0 := rfl

theorem outside_env (F : I → Op (A × Y)) (G : J → Op (B × Z)) :
    outside (env F) (env G) = collect (interchange I J A B).symm
      (fun s => outside (F s.1) (G s.2)) := by
  ext ⟨⟨⟨i,a⟩,j,b⟩,x,v⟩ ⟨⟨⟨l,c⟩,m,d⟩,y,w⟩
  simp only [collect_entry,outside,combine,left_eq,right_eq,relabel_entry,interchange,
    prodProdProdComm_apply,prodProdProdComm_symm,Matrix.add_apply,kroneckerMap_apply,env_entry,
    one_apply,Prod.mk.injEq]
  by_cases hi : i = l <;> by_cases hj : j = m <;> simp [hi,hj,ite_and]

variable [Nonempty A] [Nonempty B] [Nonempty I] [Nonempty J] [Nonempty Y] [Nonempty Z]
    [Nonempty X] {F : I → Op (A × Y)} {G : J → Op (B × Z)} {K : Op (X × Y × Z)}

theorem keep_sum (hf : ∀ i,(F i).IsHermitian) (hg : ∀ i,(G i).IsHermitian)
    (hk : K.IsHermitian) :
    exp (pressure (shared (outside (env F) (env G)) K)) =
      ∑ i,∑ j,exp (pressure (shared (outside (F i) (G j)) K)) := by
  rw [outside_env,shared_collect,collect_sum _ (fun s : I × J => shared_h
    (outside_h (hf s.1) (hg s.2)) hk),Fintype.sum_prod_type]

omit [Nonempty X] in
theorem remove_sum (hf : ∀ i,(F i).IsHermitian) (hg : ∀ i,(G i).IsHermitian)
    {U : Op (Y × Z)} (hu : U.IsHermitian) (K : Op (X × Y × Z)) :
    exp (loss (outside (env F) (env G)) K U) =
      ∑ i,∑ j,exp (loss (outside (F i) (G j)) K U) := by
  rw [outside_env,loss,couple_collect,exp_add,collect_sum _ (fun s : I × J => couple_h
    (outside_h (hf s.1) (hg s.2)) hu),Fintype.sum_prod_type]
  simp only [loss,exp_add,Finset.sum_mul]

theorem free_core {O : Op (A × Y × Z)} (ho : O.IsHermitian) :
    pressure (placeL A X _ O) = pressure O + log (Fintype.card X) := by
  have he := pressure_rename (combine_h ho (isHermitian_zero (n := X) (α := ℂ))) (move A X (Y × Z))
  rw [pressure_combine ho isHermitian_zero,pressure_zero,combine,map_zero,add_zero] at he
  exact he

theorem remove_eq {O : Op (A × Y × Z)} (ho : O.IsHermitian) (K : Op (X × Y × Z))
    {P : Field.Pair Y Z} (hp : P.herm) :
    pressure (shared O (P.deleted true K)) =
      loss O K P.sum + log (Fintype.card X) := by
  have hh : shared O (P.deleted true K) =
      placeL A X _ (couple O P.sum) - (P.price true K:ℂ) • 1 := by
    rw [shared,Pair.deleted_eq,map_sub,map_smul,map_one,couple,map_add,
      Cells.right_eq,Cells.right_eq,placeR_pair,placeL_pair,map_one,map_one]
    abel
  rw [hh,shift (embed_hermitian _ (couple_h ho hp.total)),free_core (couple_h ho hp.total),
    Pair.price,if_pos rfl,Pair.before,loss];ring


end JointAreaLaws.Conditioning
