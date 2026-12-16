import Gibbs.Tables.FiniteScale

/-! # Discharge the original single-sample criterion with uniform quantifiers -/
noncomputable section
namespace Gibbs
variable {d : ℕ} {F : Family d}

theorem one_radius (d R : ℕ) {J : ℝ} (p : 0 ≤ J) : OneRadius d R J := by
  obtain ⟨N,ε,_,_,y,l⟩ := single_radius_complete d R p
  refine ⟨Scale.need d,N,ε,y,fun r h => ?_⟩
  let G : Family d := {S | RangeOn S.sites S.D R ∧ Incident S.sites S.D J ∧
      BoundaryAt {S} (Scale.need d) r ε}
  have b : Bounds G R J := ⟨p,fun _ v => v.1,fun _ v => v.2.1⟩
  have t : BoundaryAt G (Scale.need d) r ε := fun S v => v.2.2 S rfl
  obtain ⟨α,q,g⟩ := (l G b).mpr ⟨r,h,t⟩
  exact ⟨α,q,fun S i j k => g S ⟨i,j,k⟩⟩

end Gibbs
