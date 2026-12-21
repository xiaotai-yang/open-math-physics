import JointAreaLaws.Packing.Validity

/-! Exact recombination of the six bins. An open line with these rows is the padded, reconstructed input Hamiltonian, including the degenerate case of a single group. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower Bits Segment Field
variable {d R k m : ℕ} (S : Source d R)

def binOp (h : Shape R k S.Λ.length m) (q : ℕ) :=
  ∑ Z ∈ (bin S k m q).toFinset,onFactor (layout S.Λ h) (S.part Z)

theorem final_bin (h : Shape R k S.Λ.length m) (j : Fin m) (he : ¬ j.val+1 < m) :
    bin S k m (6*j.val+5) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Z hz
  obtain ⟨ha,hb⟩ := (in_bin S).mp hz
  have ht := (short S ha).bucket_lt h
  omega

theorem no_wrap (h : Shape R k S.Λ.length m) (j : Fin m) (he : ¬ j.val+1 < m) :
    (circuit S k j).bond = 0 := by
  simp only [circuit,terms,tables,final_bin S h j he,List.map_nil,items,List.flatMap_nil,
    Step.mat,List.sum_nil]

theorem across_eq (h : Shape R k S.Λ.length m) (j : Fin m) :
    across (Letter d R) k j (circuit S k j).bond = binOp S h (6*j.val+5) := by
  by_cases he : j.val+1 < m
  · exact contribution_of S h (fun V => bridge V j) _ (fun _ hv => hv.at_edge he)
  rw [no_wrap S h j he,map_zero,binOp,final_bin S h j he];simp

theorem six (h : Shape R k S.Λ.length m) (j : Fin m) :
    factor j _ (circuit S k j).group.value +
      across (Letter d R) k j (circuit S k j).bond =
      ∑ w : Fin 6,binOp S h (6*j.val+w.val) := by
  rw [contribution,across_eq S h]
  have hw (w : Fin 3) :
      inner (Letter d R) k j w (Step.mat (terms S (6*j.val+2*w.val)
        (fun V => piece V j w))) = binOp S h (6*j.val+2*w.val) :=
    contribution_of S h (fun V => piece V j w) _ (fun _ hv => hv.within_group)
  have hl : west (Letter d R) k j (circuit S k j).west = binOp S h (6*j.val+1) :=
    contribution_of S h (fun V => towardsWest V j) _ (fun _ hv => hv.at_west)
  have hr : east (Letter d R) k j (circuit S k j).east = binOp S h (6*j.val+3) :=
    contribution_of S h (fun V => towardsEast V j) _ (fun _ hv => hv.at_east)
  rw [hl,hr];simp only [circuit,hw]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem regroup (h : Shape R k S.Λ.length m) :
    (∑ j : Fin m,∑ w : Fin 6,binOp S h (6*j.val+w.val)) = onFactor (layout S.Λ h) S.energy.mat := by
  have hr := Equiv.sum_comp (finProdFinEquiv (m := m) (n := 6)) (fun i => binOp S h i.val)
  rw [Fintype.sum_prod_type] at hr
  simp only [finProdFinEquiv_apply_val,add_comm _ (6*_)] at hr
  rw [hr,S.energy_sum,map_sum]
  have hb (q : ℕ) : (bin S k m q).toFinset =
      S.zs.toFinset.filter (fun Z => bucket R k S.Λ.length m (sites Z) = q) := by
    ext;simp
  simp only [binOp,hb,Finset.sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun Z hz => ?_
  have he := (short S (List.mem_toFinset.mp hz)).bucket_lt h
  let w : Fin (m*6) := ⟨bucket R k S.Λ.length m (sites Z),by omega⟩
  rw [sum_eq_single w]
  · exact if_pos rfl
  · intro i _ hi;exact if_neg (fun hh => hi (Fin.ext hh.symm))
  simp

theorem realization (h : Shape R k S.Λ.length m)
    (H : Line (Fin m) (Cell d R k) (Cell d R k) (Cell d R k))
    (hp : H.p = finRotate m) (hs : ∀ j,H.site j = (circuit S k j).group.value)
    (he : ∀ j,H.edge j = (circuit S k j).inter) :
    H.base = onFactor (layout S.Λ h) S.energy.mat := by
  rw [Line.base,Step.bonds,map_sum,add_comm,← sum_add_distrib,← regroup S h]
  refine sum_congr rfl fun i _ => ?_
  rw [hs,he,hp,← six S h,← factor_eq,← factor_eq];rfl


end JointAreaLaws.Packing
