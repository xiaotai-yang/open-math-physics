import JointAreaLaws.Overlap.Exterior
import JointAreaLaws.Cells.Place

/-! Remove unused dimension-one sites from interaction supports. Every matrix is unchanged, and regrouping the remaining supports can only lower the incident norm at a site. -/
noncomputable section
namespace JointAreaLaws.Layers
open Real Finset Gibbs Matrix CkgGap Equiv Plane Cells Overlap
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {D d R : ℕ} {Λ : Box D d} {b : ℝ}

def trim (Λ : Box D d) (Z : Λ.Region) := Z.filter (fun z => Λ.spin z ≠ 0)

theorem same_sites {Z : Λ.Region} {x y : Λ.Config} (h : Λ.Agree (trim Λ Z) x y) :
    Λ.Agree Z x y := by
  intro z hz
  by_cases h₀ : Λ.spin z = 0
  · apply Fin.ext
    have ha := (x z).isLt;have hb := (y z).isLt;omega
  exact h z (mem_filter.mpr ⟨hz,h₀⟩)

theorem same_out {Z : Λ.Region} {x y : Λ.Config} :
    Λ.Agree (trim Λ Z)ᶜ x y ↔ Λ.Agree Zᶜ x y := by
  constructor
  · exact fun h z hz => h z (mem_compl.mpr fun he => mem_compl.mp hz (mem_filter.mp he).1)
  intro h z hz
  by_cases ha : z ∈ Z
  · have hv : Λ.spin z = 0 := by
      by_contra he
      exact mem_compl.mp hz (mem_filter.mpr ⟨ha,he⟩)
    apply Fin.ext
    have h₁ := (x z).isLt;have h₂ := (y z).isLt;omega
  exact h _ (mem_compl.mpr ha)

theorem shrink {Z : Λ.Region} {M : Op Λ.Config} (h : Λ.Supported Z M) :
    Λ.Supported (trim Λ Z) M := by
  have hu : Acts (Equiv.refl Λ.Config) Z M := h
  refine by_entry (e := Equiv.refl Λ.Config) (A := trim Λ Z) (M := M) ?_ ?_
  · intro x y z w hx hy he hf
    exact hu.stable (x := x) (y := y) (x' := z) (y' := w)
      (same_sites hx) (same_sites hy) (same_out.mp he) (same_out.mp hf)
  exact fun x y hz => hu.zero_off (x := x) (y := y) (mt same_out.mpr hz)

def incident (Λ : Box D d) (T : Λ.Region → Op Λ.Config) (x : Λ.Point) :=
  ∑ Z : Λ.Region with x ∈ Z,‖T Z‖
def compressed (H : Λ.Local R b) (Z : Λ.Region) := ∑ Y with trim Λ Y = Z,H.term Y

variable (H : Λ.Local R b)

theorem compressed_cost (x : Λ.Point) :
    incident Λ (compressed H) x ≤ if Λ.spin x = 0 then 0 else b := by
  let f (Y : Λ.Region) := if x ∈ trim Λ Y then ‖H.term Y‖ else 0
  have hl : incident Λ (compressed H) x ≤ ∑ Y,f Y := by
    rw [← sum_fiberwise univ (trim Λ) f,incident,sum_filter]
    refine sum_le_sum fun Z _ => ?_
    split
    · rename_i h
      apply (norm_sum_le _ _).trans
      exact sum_le_sum fun Y hy => le_of_eq (if_pos ((mem_filter.mp hy).2.symm ▸ h)).symm
    exact sum_nonneg fun _ _ => by unfold f;split <;> first | exact le_rfl | exact norm_nonneg _
  apply hl.trans
  by_cases h : Λ.spin x = 0
  · simp [h,f,trim]
  simpa [f,trim,h,sum_filter] using H.strength x

def restrict (H : Λ.Local R b) : Λ.Local R b where
  E := H.E
  term := compressed H
  total := H.total.trans (sum_fiberwise univ (trim Λ) H.term).symm
  hermitian _ := by
    unfold compressed;rw [IsHermitian,conjTranspose_sum];exact sum_congr rfl fun _ _ => (H.hermitian _).eq
  support _ := Box.Supported.sum _ _ (fun Y hy => (mem_filter.mp hy).2 ▸ shrink (H.support Y))
  range := by
    intro Z h
    by_contra he
    apply h
    refine sum_eq_zero fun Y hy => ?_
    by_contra hn
    apply he
    rw [← (mem_filter.mp hy).2]
    exact fun _ hx _ hy => H.range Y hn _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
  strength x := by
    apply (compressed_cost H x).trans
    split
    · exact (sum_nonneg fun _ _ => norm_nonneg _).trans (H.strength x)
    exact le_rfl


end JointAreaLaws.Layers
