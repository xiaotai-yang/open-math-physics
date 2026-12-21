import JointAreaLaws.Markov

/-!
# A unitary product approximation

Use the commutator estimate already proved for the ordered norm. For
ordinary operator norm the uniform bound is one at all times. Subtract
the initial value before integrating to obtain a norm of a difference.
-/
noncomputable section
namespace ThermalSeparability.Locality
open Matrix Gibbs JointAreaLaws CkgGap Finset Real
open JointAreaLaws.Box JointAreaLaws.Box.Window
open scoped Matrix.Norms.L2Operator

variable {D d R r : ℕ} {Λ : Box D d} {b y v c T : ℝ}

def pieces (W : Λ.Window R b) (T : ℝ) :=
  flow W.J T * (flow W.O (-T) * flow W.T T)

theorem product_error (W : Λ.Window R b) {w : Λ.Point → ℝ}
    (f : Window.TestFn Λ) (hf : ‖f‖ ≤ 1)
    (hw : W.Weight w y) (hb : 0 < b)
    (hv : v = 2 * localCost D d R * y*b)
    (hc : siteCost D d R * volumeCost D R * W.charge w ≤ c)
    (hT : 0 ≤ T) :
    ‖f (flow W.K T - pieces W T)‖ ≤ c/v * (exp (v*T) - 1 - v*T) := by
  have hp := localCost_pos D R Λ.size_pos
  have hy := zero_lt_one.trans_le hw.ge
  have hv' : 0 < v := by rw [hv]; positivity
  have hG : W.Growth f T (fun _ => 0) 1 := by
    intro t V L M path _ hl hm
    simp only [exp_zero,one_mul]
    exact (f.le_opNorm _).trans
      (mul_le_one₀ hf (norm_nonneg _) (contract (contract hl.norm path.norm) hm.2))
  let g := fun t => c/v * (exp (v*t) - 1 - v*t)
  have hd (t : ℝ) : HasDerivAt g (c*(exp (v*t)-1)) t := by
    have a := (hasDerivAt_id' t).const_mul v
    convert (((a.exp.sub_const 1).sub a).const_mul (c/v)) using 1
    field_simp
  let F := fun t => f (1 * flow W.J (T-t) * W.advance 1 t * (flow W.O (t-T) * flow W.T T))
  have he := compare hT
    (fun t => (W.factor_deriv f 1 (flow W.T T) 1 T t).sub_const (F 0)) hd
  have hz : ‖F 0-F 0‖ ≤ g 0 := by simp [g]
  have hi := he hz (by
    intro t ht ht'
    have hL := (Before.one W).mulAB (W.flow_local W.AB (T-t)) (norm_flow (W.gen_star _) _)
    have hM : W.Post (flow W.O (t-T) * flow W.T T) :=
      (show W.Post (flow W.O (t-T)) from
        ⟨(W.flow_local _ _).mono inter_subset_right,norm_flow (W.gen_star _) _⟩).mul (Post.flow W T)
    have path : W.Path t (W.advance 1 t) := by
      simpa only [zero_add,advance] using (Path.start (W := W)).run t ht
    have hi := hG.rate zero_le_one monotoneOn_const hw hb hv hc hL path ht' hM
    simpa only [exp_zero,one_mul] using hi)
  have hu : flow W.T (-T) * flow W.T T = 1 := by
    simpa using flow_cancel (W.gen_star W.BC) (-T)
  have h0 : F 0 = f (pieces W T) := by simp [F, pieces]
  change ‖F T - F 0‖ ≤ _ at hi
  rw [h0] at hi
  simpa only [F,sub_self,JointAreaLaws.flow_zero,advance,Matrix.mul_assoc,hu,mul_one,one_mul,map_sub,g] using hi

theorem factor (W : Λ.Window R b) (hR : 0 < R) (hb : 0 < b) (hy : 1 ≤ y)
    (gap : Λ.Gap W.A W.C r) (hT : 0 ≤ T) :
    ‖flow W.K T - pieces W T‖ ≤
      volumeCost D R * Λ.boundary W.A * tailBudget (steps R r) (velocity D d R) b y T := by
  obtain ⟨i,hi,j,hj,_⟩ := gap.1
  obtain ⟨e,he,_⟩ := Λ.first_exit W.A i j hi (disjoint_right.mp W.disjoint hj)
  have hw := W.weight hR hy ⟨e,he⟩
  let v := velocity D d R*b*y
  let c := volumeCost D R * Λ.boundary W.A * v / y^steps R r
  have hvol := zero_lt_one.trans_le (volume_one D R)
  have hbase := growthBase_ge D
  have hsite : 0 ≤ siteCost D d R := by unfold siteCost; positivity
  have hvel := velocity_pos D R Λ.size_pos
  have yp := zero_lt_one.trans_le hy
  have vp : 0 < v := by unfold v; positivity
  have ev : v = 2 * localCost D d R * (growthBase D*y)*b := by unfold v velocity; ring
  have hc : siteCost D d R * volumeCost D R * W.charge (Λ.boundaryWeight W.A R y) ≤ c := by
    apply (mul_le_mul_of_nonneg_left (W.charge_bound hR hb hy gap) (by positivity :
      0 ≤ siteCost D d R * volumeCost D R)).trans
    unfold c v velocity localCost
    calc
      _ = volumeCost D R * Λ.boundary W.A *
        (1*(2*siteCost D d R*volumeCost D R)*1*b*y) / y^steps R r := by ring
      _ ≤ _ := by gcongr; linarith
  obtain ⟨f,hf,hi⟩ := exists_dual_vector'' ℂ (flow W.K T - pieces W T)
  have h := product_error W f hf hw hb ev hc hT
  rw [hi,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  apply h.trans_eq
  unfold tailBudget
  rw [abs_of_nonneg hT]
  change c/v * (exp (v*T) - 1 - v*T) =
    volumeCost D R * Λ.boundary W.A * ((exp (v*T) - 1 - v*T)/_)
  unfold c
  field_simp

end ThermalSeparability.Locality
