import JointAreaLaws.Endpoints
import JointAreaLaws.SimultaneousLaw
import JointAreaLaws.DynamicalLaw
import JointAreaLaws.EnergyOrigin
import JointAreaLaws.GrowthRates

/-!
Entry point for the three theorems and four numbered corollaries of
`join-area-laws-revised-lean.tex`. The two propositions used in the upper
bounds and the versions covering every tolerance are included as well.
The lower bound follows from the stronger simultaneous version in the
longer draft.
-/
namespace JointAreaLaws

structure Results : Prop where
  mutualInfo : MutualInformationLaw
  conditional : ConditionalInformationLaw
  lower : MatchingLowerBounds
  simultaneous : SimultaneousLowerBounds
  reflected : ReflectedLaw
  gibbs : GibbsSimulation
  correlators : CorrelatorSimulation
  dynamical : DynamicalSchmidtLaw
  thermal : ThermalLaw
  locality : RealTimeLaw
  allHeat : ∀ d R : ℕ, 1 ≤ R → Input.HeatAtAll d R
  allProbes : ∀ d R k : ℕ, 1 ≤ R →
    (∀ c : ℝ, 0 < c → Input.ProbesAtAll d R k (fun s => |s| ≤ c)
      (fun b _ x => 1+fastScale b x)) ∧
    Input.ProbesAtAll d R k (fun _ => True) (fun b s x => timeScale b s+x)

theorem paper : Results where
  mutualInfo := mutual_information
  conditional := conditional_mutual_information
  lower := matching_from_simultaneous
  simultaneous := simultaneous_lower_bounds
  reflected := reflected_entropy
  gibbs := gibbs_simulation
  correlators := correlator_simulation
  dynamical := dynamical_schmidt
  thermal := thermal_area_law
  locality := real_time_locality
  allHeat := Input.full_heat
  allProbes := Input.full_correlators

end JointAreaLaws
