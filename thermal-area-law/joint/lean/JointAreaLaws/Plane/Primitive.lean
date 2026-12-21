import JointAreaLaws.Plane.Resolvent

/-!
Integrate the variational comparison by the mean value theorem on
three intervals. Strict positivity makes the endpoints regular too.
-/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Real Finset
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def primitive (ρ σ : State I) (s : ℝ) :=
  ∑ i, ∑ j, (ρ.p i * (log (denom (ρ.p i) (σ.p j) s) - log (σ.p j)) -
    s * (ρ.p i - σ.p j)) * ‖ρ.overlap σ i j‖^2

@[simp] theorem start_value (ρ σ : State I) : primitive ρ σ 0 = 0 := by simp [primitive,denom]

@[simp] theorem end_value (ρ σ : State I) : primitive ρ σ 1 = ρ.entropy σ := by
  simp only [primitive,denom,sub_self,zero_mul,one_mul,zero_add,sub_mul,
    sum_sub_distrib,ρ.weighted_row σ ρ.p,ρ.weighted_col σ σ.p,ρ.sum,σ.sum,
    sub_zero,State.entropy_spectral]

theorem scalar_deriv {p q s : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (fun x => p * (log (denom p q x) - log q) - x * (p-q))
      ((1-s) * ((p-q)^2 / denom p q s)) s := by
  have hd : HasDerivAt (denom p q) (p-q) s := by
    have h := (((hasDerivAt_id' s).const_sub 1).mul_const q).add ((hasDerivAt_id' s).mul_const p)
    convert h using 1
    ring
  have hn := (denom_pos hp hq hs).ne'
  have h := ((((hd.log hn).sub_const (log q)).const_mul p).sub ((hasDerivAt_id' s).mul_const (p-q)))
  convert h using 1
  field_simp
  unfold denom
  ring

theorem primitive_deriv (ρ σ : State I) (hp : ρ.Faithful) (hq : σ.Faithful)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (primitive ρ σ) ((1-s)*divergenceAt ρ σ s) s := by
  simp only [divergenceAt,mul_sum,← mul_assoc]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (scalar_deriv (hp _) (hq _) hs).mul_const _

theorem differential_lower {f g : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) (hg : ∀ x ∈ Set.Icc a b, k ≤ g x) :
    k * (b-a) ≤ f b - f a := by
  apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv _ _ _
    _ (Set.left_mem_Icc.mpr hab) _ (Set.right_mem_Icc.mpr hab) hab
  · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hf x (interior_subset hx)).deriv]
    exact hg x (interior_subset hx)

theorem entropy_window {ρ σ : State I} {θ τ : State J}
    (hp : ρ.Faithful) (hq : σ.Faithful) (ht : θ.Faithful) (hu : τ.Faithful)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, divergenceAt θ τ s ≤ divergenceAt ρ σ s)
    (hg : ∀ s ∈ Set.Icc a b, c ≤ (1-s)*(divergenceAt ρ σ s-divergenceAt θ τ s)) :
    c*(b-a) ≤ ρ.entropy σ - θ.entropy τ := by
  let f (s) := primitive ρ σ s - primitive θ τ s
  let g (s) := (1-s)*(divergenceAt ρ σ s-divergenceAt θ τ s)
  have hf (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (g s) s := by
    unfold g; rw [mul_sub]
    exact (primitive_deriv ρ σ hp hq hs).sub (primitive_deriv θ τ ht hu hs)
  have h₀ (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : 0 ≤ g s :=
    mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (h _ hs))
  have h₁ := differential_lower ha (fun s hs => hf s ⟨hs.1,hs.2.trans (hab.trans hb)⟩)
    (fun s hs => h₀ s ⟨hs.1,hs.2.trans (hab.trans hb)⟩)
  have h₂ := differential_lower hab (fun s hs => hf s ⟨ha.trans hs.1,hs.2.trans hb⟩) hg
  have h₃ := differential_lower hb (fun s hs => hf s ⟨(ha.trans hab).trans hs.1,hs.2⟩)
    (fun s hs => h₀ s ⟨(ha.trans hab).trans hs.1,hs.2⟩)
  simp only [f,start_value,end_value] at h₁ h₂ h₃
  linarith

end JointAreaLaws.Plane
