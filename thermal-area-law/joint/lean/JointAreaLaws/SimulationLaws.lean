import JointAreaLaws.Serialize.Complete

/-!
Corollaries 2 and 3. The machine, input-precision offset and growth constant
are fixed before the chain length, temperature and requested accuracy.
The trace output also includes both trains required in the bit model.
-/
namespace JointAreaLaws

/-- Corollary 2, including the output of log Z, the purified train and its
positive normalized double layer. -/
theorem gibbs_simulation : GibbsSimulation := by
  apply Input.toGibbs
  intro d R hr
  obtain ⟨m,hm,_,hs⟩ := Packing.settings d 0 hr true (le_refl (0:ℝ))
  exact ⟨m,hm,Serialize.heat_all hm hs⟩

/-- Corollary 3 for bounded and arbitrary times, with one uniform program
per choice of fixed parameters in each regime. -/
theorem correlator_simulation : CorrelatorSimulation := by
  apply Input.toCorrelators
  intro d R k hr fast c hc
  obtain ⟨m,hm,he,hs⟩ := Packing.settings d k hr fast hc
  exact ⟨m,hm,he,Serialize.probes_all hs⟩

end JointAreaLaws
