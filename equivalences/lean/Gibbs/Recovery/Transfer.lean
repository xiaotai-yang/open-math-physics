import Gibbs.Recovery.Weights

/-! # Short-time comparison for finite interaction networks -/
noncomputable section
open Real Set
namespace Gibbs.Recovery

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace Network

variable {n : Network X ι} {A B : Set X} {V : Set (Probe X)}
  {w : ι → ℝ} {v u R : ℝ} {x : X} {φ : Probe X}

variable (d : n.Data A B V) (r : n.Rules) (s : n.SpeedAt w v)
include d r s

theorem Data.propagates : Spreads n.full n.cut A V n.P w v := by
  refine ⟨r.below,fun i => ⟨i,rfl⟩,s.2.1,s.1,fun i => ?_⟩
  by_cases hi : i ∈ n.near
  · exact Or.inl (s.2.2.1 i hi)
  refine Or.inr ⟨fun x hx => ?_,?_,?_⟩
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, d.quiet i hi _ hx,
      sub_self]
  · rintro _ ⟨j,rfl⟩ x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      map_sub, r.commute i j x]
  · rintro _ ⟨L,l,a,h,_,rfl⟩
    refine ⟨L+n.mix (n.change i a), ⟨L,l,0,r.zero,_,h.toggle i,by rw [add_zero]⟩,
      fun _ _ _ _ _ b R p g => ?_⟩
    rw [r.defect n hi l]
    exact d.changed r s b p g hi h

theorem Data.separates : Separates n.full n.cut A V n.P w v (n.endCost w) := by
  refine ⟨d.propagates r s,Finset.sum_nonneg
    (fun j _ => mul_nonneg (r.pos j) (s.2.1 j).le),Subset.rfl,
    fun _ _ p φ h => d.local_read _ h _ (d.inside p),?_⟩
  rintro _ ⟨L,l,Q,q,a,h,rfl⟩
  refine ⟨L+n.mix (n.trimmed a),⟨L,l,n.trimmed a,h.trim,
    fun i hi => if_pos hi,rfl⟩,fun t x u φ p b R _ g => ?_⟩
  simp only [ContinuousLinearMap.add_apply, d.remote Q q _ (d.inside p),
    add_zero,add_sub_add_left_eq_sub]
  exact d.removed r b g h

omit s in
theorem Data.cost : CutCost n.full n.source A V n.startCost := by
  have sub (x) (hx : x ∈ A) : x ∈ B := d.inside (.start hx)
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => r.pos i),
    Subset.rfl, fun _ _ p => d.seeds p, fun ψ b _ hx => d.local_read _ b _ (sub _ hx), ?_⟩
  rintro _ ⟨L,l,Q,q,a,h,rfl⟩
  refine ⟨L,l,fun u φ b H _ k x hx => ?_⟩
  simp only [ContinuousLinearMap.add_apply, d.remote Q q _ (sub _ hx),
    add_zero,sub_add_cancel_left,map_neg,norm_neg]
  exact d.source_bound r b hx k h

end Network
end Gibbs.Recovery
