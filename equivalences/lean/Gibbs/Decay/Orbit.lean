import Gibbs.Decay.MixPath

/-! # A trajectory with its initial frame and its memory marginal fixed -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {ι : Type} [Fintype ι]

lemma orbit (D : Energy μ) (P : ι → Op μ) (h : ρ.Marginal η) :
    ∃ R : ℝ → State (μ × κ), Run (amplify (CKG.generator D P) κ) ρ R ∧
      ∀ t, 0 ≤ t → (R t).Marginal η := by
  let R (t : ℝ) := if i : 0 < t then (CKG.output_memory D P ρ i.le).choose else ρ
  have d (t : ℝ) (i : 0 ≤ t) :
      Evolves (amplify (CKG.generator D P) κ) t ρ (R t) ∧ (R t).Marginal η := by
    rcases i.eq_or_lt with rfl|k
    · have e : R 0 = ρ := by simp [R]
      rw [e]
      exact ⟨fun A => by simp,h⟩
    · have e := (CKG.output_memory D P ρ k.le).choose_spec
      rw [show R t = _ from dif_pos k]
      exact ⟨e.1,e.2 η h⟩
  exact ⟨R,⟨by simp [R],fun t i => (d t i).1⟩,fun t i => (d t i).2⟩

lemma small_pos : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with s l k
  exact ⟨l,le_of_lt k⟩

lemma limit_mix [Nonempty μ] (D : Energy μ) (T : State κ) (h : ρ.Marginal η) :
    Tendsto (fun a => (mix (D.gibbs.prod T) ρ a).entropy (D.gibbs.prod (mix T η a)))
      (𝓝[>] 0) (𝓝 (ρ.entropy (D.gibbs.prod η))) := by
  refine memory_limit D (R := mix (D.gibbs.prod T) ρ) (M := mix T η) h
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [small_pos] with a i
  have k : a ∈ Icc (0:ℝ) 1 := ⟨i.1.le,i.2⟩
  exact ⟨k.1,mix_mem _ _ h k,change _ _ k⟩

end Gibbs.Decay
