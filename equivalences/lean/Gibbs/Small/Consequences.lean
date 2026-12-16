import Gibbs.Small.Mixing
import Gibbs.Static.Clustering

/-!
# Consequences of relaxation controlled by the support of the observable
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ} {F : Family d} {S : Sample d} {K b ε : ℝ}

def LocalTests (F : Family d) :=
  ∃ K b : ℝ, 1 ≤ K ∧ 0 < b ∧ ∀ S ∈ F, Relaxes S K b

theorem Relaxes.rapid (m : Relaxes S K b) (hk : 1 ≤ K) (hb : 0 < b) :
    RapidAt S.sampler S.target S.size (overhead K b) (2/b) := by
  intro ε he hu t ht ρ A
  have h₀ := (mixTime_nonneg S.size (overhead_pos hk hb).le (by positivity : 0 ≤ 2/b)
    he (by linarith)).trans ht
  have z := m S.sites (Subset.refl _) S.cube.nonempty t h₀ ρ A
  rw [localOp_id] at z
  apply z.trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg A)
  have h : 0 < K := by linarith
  have u := mixing_budget S.size hk hb he ht
  have p : 0 ≤ exp (-b*t) * K * S.size := by positivity
  change K * (S.size:ℝ) * exp (-b*t) ≤ ε
  linarith [show ε^2 ≤ ε by nlinarith,mul_pos (exp_pos (-b*t)) h]

theorem LocalTests.rapid (m : LocalTests F) : Rapid F := by
  obtain ⟨K,b,hk,hb,u⟩ := m
  exact ⟨overhead K b,2/b,overhead_pos hk hb,by positivity,fun S hs => (u S hs).rapid hk hb⟩

theorem LocalTests.allSizes (m : LocalTests F) (h : Regular F) : AllSizes F := by
  obtain ⟨K,b,hk,hb,u⟩ := m
  obtain ⟨κ,C,c,hκ,hC,hc,prop⟩ := h.propagates
  have p : 0 < K := by linarith
  let g := min c (b*κ)
  refine ⟨C+K,g,by positivity,by unfold g; positivity,?_⟩
  intro S hs I i hn r E A
  let w := Window.full r i
  obtain ⟨ρ,hρ⟩ := w.exists_input E
  have first := prop S hs S I r w hn E ρ hρ A
  rw [norm_sub_rev] at first
  have second := u S hs I i hn (κ*r) (by positivity) ρ A
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (ρ.mean (flow S.sampler (κ*r) (localOp i A))) _).trans
  apply (add_le_add first second).trans
  have e₁ : exp (-c*r) ≤ exp (-g*r) := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have e₂ : exp (-b*(κ*r)) ≤ exp (-g*r) := by
    rw [← mul_assoc, neg_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_right _ _)) (by positivity))
  rw [add_mul, add_mul, add_mul]
  have hI : (I.card:ℝ) ≤ 1+I.card := by simp
  exact add_le_add (by gcongr) (by gcongr)

theorem LocalTests.results (m : LocalTests F) (h : Regular F) :
    Rapid F ∧ Gap F ∧ Boundary F ∧ Clusters F :=
  ⟨m.rapid,m.rapid.gap,(m.allSizes h).boundary,(m.allSizes h).clusters h⟩

end Gibbs
