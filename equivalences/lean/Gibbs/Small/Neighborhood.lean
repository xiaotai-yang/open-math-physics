import Gibbs.Small.Consequences

/-!
# Weak quantum interactions and changes of the interaction table

The dynamics uses the total energy. The terms of the interaction table
also specify which restrictions are permitted, so we distinguish bounds
on that table from the existence of a second, small representation.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d R : ℕ} {F : Family d} {K b δ : ℝ}

def Represented (S : Sample d) (R : ℕ) (δ : ℝ) :=
  ∃ V : Interaction d, HermitianOn S.sites V ∧ S.energy.mat = total S.sites V ∧
    RangeOn S.sites V R ∧ Incident S.sites V δ

lemma total_zero (Λ : Region d) : total Λ 0 = 0 := by
  unfold total
  refine sum_eq_zero fun X hx => ?_
  rw [term_eq (mem_supports.mp hx).2, Pi.zero_apply, map_zero]

lemma Represented.zero {S : Sample d} (h : S.energy.mat = 0) (p : 0 ≤ δ) :
    Represented S R δ := by
  refine ⟨0,fun _ _ => by simp [IsHermitian],h.trans (total_zero _).symm,
    fun X _ hn => (hn rfl).elim,fun x hx => ?_⟩
  simpa using p

lemma energy_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {D V : Op ι}
    (h : D = V) (p : D.IsHermitian) (q : V.IsHermitian) :
    Energy.ofHermitian D p = Energy.ofHermitian V q := by subst V; rfl

lemma Represented.relax {S : Sample d} (h : Represented S R δ)
    (p : ∀ T : Sample d, RangeOn T.sites T.D R → Incident T.sites T.D δ → Relaxes T K b) :
    Relaxes S K b := by
  obtain ⟨V,hv,e,r,i⟩ := h
  let T : Sample d := ⟨S.sites,S.cube,V,hv⟩
  have a : S.energy = T.energy := energy_congr (S.energy_mat.symm.trans e) _ _
  have g := p T r i
  intro I u hn t ht ρ A
  unfold Sample.sampler Sample.target
  rw [a]
  exact g I u hn t ht ρ A

theorem small_interactions (d R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Family d, (∀ S ∈ F, Represented S R δ) → LocalTests F := by
  obtain ⟨δ,K,hδ,hK,m⟩ := small_relaxes d R
  exact ⟨δ,hδ,fun _ h => ⟨K,CKG.rate/2,hK,half_pos CKG.rate_pos,
    fun S hs => (h S hs).relax m⟩⟩

theorem zero_relaxes (z : ∀ S ∈ F, S.energy.mat = 0) : LocalTests F := by
  obtain ⟨δ,hδ,m⟩ := small_interactions d 0
  exact m F fun S hs => Represented.zero (z S hs) hδ.le

theorem robust_of_zero (h : Regular F) (z : ∀ S ∈ F, S.energy.mat = 0) :
    Robust F := by
  intro R
  obtain ⟨δ,hδ,m⟩ := small_interactions d R
  refine ⟨δ,hδ,AllSizes.clusters (LocalTests.allSizes (m _ ?_)
    (h.perturb hδ.le)) (h.perturb hδ.le)⟩
  rintro _ ⟨S,hs,V,hv,r,i,rfl⟩
  exact ⟨V,hv,by rw [S.change_energy, z S hs, zero_add]; rfl,r,i⟩

theorem weak_results (d R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Family d, Bounds F R δ →
      Rapid (localize F) ∧ Gap (localize F) ∧ Boundary (localize F) ∧ Clusters (localize F) := by
  obtain ⟨δ,hδ,m⟩ := small_interactions d R
  refine ⟨δ,hδ,fun F b => ?_⟩
  exact (m _ (fun S hs => ⟨S.D,S.herm,S.energy_mat,b.localize.range S hs,
    b.localize.incident S hs⟩)).results ⟨R,δ,b.localize⟩

end Gibbs
