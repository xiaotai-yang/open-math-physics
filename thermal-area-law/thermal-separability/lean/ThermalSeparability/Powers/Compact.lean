import ThermalSeparability.Powers.Word

/-!
Compact parametrizations of lists of positive semidefinite factors of
norm one. All continuity assertions concern physical matrices, independent
of the eigenbases used to represent states.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}


omit [DecidableEq A] in
theorem psd_closed (A : Type) [Fintype A] : IsClosed {X : Op A | X.PosSemidef} := by
  rw [isClosed_iff_forall_filter]
  intro X l hl hm hx
  exact psd_limit (show Tendsto id l (𝓝 X) by rw [tendsto_id'];exact hx)
    (le_principal_iff.mp hm)

def sphere (A : Type) [Fintype A] [DecidableEq A] := {X : Op A | X.PosSemidef ∧ ‖X‖ = 1}

theorem sphere_compact (A : Type) [Fintype A] [DecidableEq A] : IsCompact (sphere A) := by
  have h : sphere A = Metric.sphere 0 1 ∩ {X : Op A | X.PosSemidef} := by
    ext X
    simp [sphere,and_comm]
  rw [h]
  exact (isCompact_sphere _ _).inter_right (psd_closed _)

structure Bundle (S : Plan A) where
  V : Type
  [top : TopologicalSpace V]
  domain : Set V
  compact : IsCompact domain
  read : V → Word A
  normal : ∀ x ∈ domain, Normal (read x)
  plan : ∀ x, shape (read x) = S
  onto : ∀ F : Word A, shape F = S → Normal F → ∃ x ∈ domain, read x = F
  cont : Continuous (fun x => product (read x))
  bill : ∀ {I : Type} {l : Filter I} {y : I → V} {t : I → ℝ} {x : V} {s : ℝ},
    Tendsto y l (𝓝 x) → Tendsto t l (𝓝 s) → Good (read x) → Nonneg S s →
    (∀ᶠ i in l, Good (read (y i))) → (∀ᶠ i in l, Nonneg S (t i)) →
    Tendsto (fun i => levy (read (y i)) (t i)) l (𝓝 (levy (read x) s))

attribute [instance] Bundle.top

omit [Fintype A] [DecidableEq A] in
theorem Nonneg.cons {s : Slot A} {S : Plan A} {t : ℝ} :
    Nonneg (s::S) t ↔ 0 ≤ s.u t ∧ Nonneg S t := by simp [Nonneg]

def emptyBundle (A : Type) [Fintype A] [DecidableEq A] : Bundle ([] : Plan A) where
  V := Unit
  domain := Set.univ
  compact := isCompact_univ
  read _ := []
  normal _ _ := normal_nil
  plan _ := rfl
  onto F h _ := by
    have he : F = [] := by simpa [shape] using h
    exact ⟨(),Set.mem_univ _,he.symm⟩
  cont := continuous_const
  bill := fun _ _ _ _ _ _ => tendsto_const_nhds

def consBundle {S : Plan A} (s : Slot A) (B : Bundle S) : Bundle (s::S) where
  V := Op s.D.L × B.V
  domain := sphere s.D.L ×ˢ B.domain
  compact := (sphere_compact _).prod B.compact
  read x := (⟨s,x.1⟩ : Factor A)::B.read x.2
  normal x h := (normal_cons ..).mpr ⟨h.1,B.normal _ h.2⟩
  plan x := by rw [shape_cons,B.plan]
  onto F h k := by
    cases F with
    | nil => simp at h
    | cons f F =>
      obtain ⟨p,C⟩ := f
      rw [shape_cons,List.cons.injEq] at h
      obtain ⟨rfl,e⟩ := h
      rw [normal_cons] at k
      obtain ⟨x,hx,rfl⟩ := B.onto _ e k.2
      exact ⟨(C,x),⟨k.1,hx⟩,rfl⟩
  cont := (s.D.continuous_inc.comp continuous_fst).mul (B.cont.comp continuous_snd)
  bill := by
    intro I l y t x a hy ht hg hn hyg hyn
    rw [good_cons] at hg
    rw [Nonneg.cons] at hn
    simp only [good_cons] at hyg
    simp only [Nonneg.cons] at hyn
    have hv := (s.slope a).continuousAt.tendsto.comp ht
    exact (limit_fee hg.1 (continuous_fst.continuousAt.tendsto.comp hy) (hyg.mono fun i hi => hi.1) hv hn.1
      (hyn.mono fun i hi => hi.1)).add (B.bill (continuous_snd.continuousAt.tendsto.comp hy) ht hg.2 hn.2
        (hyg.mono fun i hi => hi.2) (hyn.mono fun i hi => hi.2))

def bundle : (S : Plan A) → Bundle S
  | [] => emptyBundle A
  | s::S => consBundle s (bundle S)

end ThermalSeparability.Powers
