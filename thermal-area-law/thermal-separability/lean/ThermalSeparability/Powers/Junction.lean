import ThermalSeparability.Powers.Schedule

/-! Insert and delete the identity at the two endpoints. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {F G : Word A} {L R J : List (Cut A)} {D : Cut A} {Z : Op A} {a w K : ℝ}

theorem enter (h : Represents (moved w L ++ waiting w (D::R)) X F Z) (a : ℝ) :
    ∃ G, Represents (transfer L D R a w) X G Z ∧ total G a Z = total F a Z := by
  obtain ⟨B,T,rfl,hb,ht⟩ := List.map_eq_append_iff.mp h.1
  obtain ⟨⟨s,C⟩,Y,rfl,e,hy⟩ := List.map_eq_cons_iff.mp ht
  change s = fixed D.big w at e
  subst s
  let f : Factor A := ⟨rise a D,1⟩
  let g : Factor A := ⟨fall a w D,C⟩
  have k := h.2.1
  rw [good_append,good_cons] at k
  have he : f.op = 1 := map_one (D.small.inc)
  have hf : f.amount a = 0 := by
    change fee (a-a) (1:Op D.small.L) = 0
    rw [sub_self,fee_zero,norm_one,log_one]
  have hg : g.amount a = (⟨fixed D.big w,C⟩ : Factor A).amount a := by
    change fee (a+w-a) C = fee w C
    rw [add_sub_cancel_left]
  refine ⟨B ++ f::g::Y,⟨?_,?_,h.2.2.1,?_⟩,?_⟩
  · rw [transfer,shape_append,shape_cons,shape_cons,show shape B = moved w L from hb,
      show shape Y = waiting w R from hy]
  · exact (good_append ..).mpr ⟨k.1,(good_cons ..).mpr ⟨PosDef.one,(good_cons ..).mpr k.2⟩⟩
  · rw [←h.2.2.2,product_append,product_cons,he,one_mul,product_cons,product_append,product_cons]
    rfl
  · rw [total,total,levy_append,levy_cons,hf,zero_add,levy_cons,hg,levy_append,levy_cons]

theorem leave [Nonempty A] (h : Best (transfer L D R a w) X (a+w) F Z)
    (v : Segment (transfer L D R a w) a (a+w)) :
    ∃ G, Represents (moved w (L++[D]) ++ waiting w R) X G Z ∧
      total G (a+w) Z = total F (a+w) Z := by
  obtain ⟨B,T,rfl,hb,ht⟩ := List.map_eq_append_iff.mp h.1.1
  obtain ⟨⟨s,C⟩,Y,rfl,e,hy⟩ := List.map_eq_cons_iff.mp ht
  change s = rise a D at e
  subst s
  obtain ⟨⟨r,E⟩,J,rfl,e,hj⟩ := List.map_eq_cons_iff.mp hy
  change r = fall a w D at e
  subst r
  have fit := h.fitted (v.weights _ (Set.right_mem_Icc.mpr v.lt.le)) v.nested
    (v.nonneg.trans_lt v.lt)
  have eq : E = 1 := by
    have hm := fit ⟨fall a w D,E⟩ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
    rcases hm.2 with ⟨_,e⟩|⟨ha,_⟩
    · exact e
    change 0 < a+w-(a+w) at ha
    linarith
  subst E
  let f : Factor A := ⟨fixed D.small w,C⟩
  have k := h.1.2.1
  rw [good_append,good_cons,good_cons] at k
  have he : (⟨fall a w D,1⟩ : Factor A).op = 1 := map_one D.big.inc
  have hf : (⟨fall a w D,1⟩ : Factor A).amount (a+w) = 0 := by
    change fee (a+w-(a+w)) (1:Op D.big.L) = 0
    rw [sub_self,fee_zero,norm_one,log_one]
  have hg : (⟨rise a D,C⟩ : Factor A).amount (a+w) = f.amount (a+w) := by
    change fee (a+w-a) C = fee w C
    rw [add_sub_cancel_left]
  refine ⟨B ++ f::J,⟨?_,(good_append ..).mpr ⟨k.1,(good_cons ..).mpr ⟨k.2.1,k.2.2.2⟩⟩,
    h.1.2.2.1,?_⟩,?_⟩
  · rw [shape_append,shape_cons,show shape B = moved w L from hb,
      show shape J = waiting w R from hj,moved,moved,List.map_append,List.append_assoc];rfl
  · rw [←h.1.2.2.2,product_append,product_cons,product_append,product_cons,product_cons,he,one_mul]
    rfl
  · rw [total,total,levy_append,levy_cons,levy_append,levy_cons,hg,levy_cons,hf,zero_add]

theorem advance [Nonempty A] {U : Flow A} (h : Growing (L++D::R)) (hx : X.PosDef)
    (hu : U.H.IsHermitian) (he : entropyCondition U.H D) (hk : Budget (L++D::R) U.H K)
    (hK : 0 ≤ K) (hw : 0 < w) (hb : w ≤ 1/2) (ha : 0 ≤ a)
    (k : Represents (moved w L ++ waiting w (D::R)) (U.run X a) F Z) :
    ∃ G W, Represents (moved w (L++[D]) ++ waiting w R) (U.run X (a+w)) G W ∧
      total G (a+w) W ≤ total F a Z + 16*K*w^2*w := by
  obtain ⟨T,hT,e⟩ := enter k a
  have v := transfer_segment h ha hw
  obtain ⟨J,W,hj,hh⟩ := integrate v hx (transfer_limit h hu he hk hw hb a) (by positivity) hT
  obtain ⟨G,hg,g⟩ := leave hj v
  rw [g.symm,e,add_sub_cancel_left] at hh
  exact ⟨G,W,hg,hh⟩

end ThermalSeparability.Powers
