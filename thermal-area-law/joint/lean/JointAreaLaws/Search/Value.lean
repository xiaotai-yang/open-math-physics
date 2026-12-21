import JointAreaLaws.Search.Double

/-! After the two-window comparison the numerical search only needs to resolve the objective to the square of its mesh size. -/
noncomputable section
namespace JointAreaLaws.Search
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Stitch Cells
variable {A B C X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype C] [DecidableEq C] [Nonempty C]
  {L : Op (A × X)} {R : Op (C × X)} {N : Op (B × Y)} {S : Op (C × Y)}
  {c d b h : ℝ} {n : ℕ}

theorem choose_pair (h₁ : Window L R c) (h₂ : Window N S d)
    (E : Energy (A × B)) (G : Energy C)
    (hb : 2*radius (outside L N) (center R S) E G ≤ b) :
    ∃ (U : Op X) (V : Op Y), U.IsHermitian ∧ V.IsHermitian ∧ ‖U‖ ≤ b ∧ ‖V‖ ≤ b ∧
    loss (outside L N) (center R S) (combine U V) ≤
      pressure (shared (outside L N) (center R S)) + (c+d) := by
  let x : X := Classical.arbitrary X
  let y : Y := Classical.arbitrary Y
  have hz := radius_nonneg (outside L N) (center R S) E G
  obtain ⟨U,V,hu,hv,h⟩ := double h₁ h₂
  have ha := outside_h h₁.1 h₂.1
  have hg := center_h h₁.2.1 h₂.2.1
  rw [← loss_trim ha hg hu hv x y] at h
  rcases le_total (loss (outside L N) (center R S) (combine (trim x U) (trim y V)))
      (loss (outside L N) (center R S) 0) with hl|hl
  · have hx := pinned U x
    have hy := pinned V y
    have he : combine (trim x U) (trim y V) (x,y) (x,y) = 0 :=
      (anchors_left _ _ _ hy _ _).trans hx
    have ht := (Mesh.pinned_bound ha hg E G (x,y) _
      (combine_h (trim_adj hu x) (trim_adj hv y)) he hl).trans hb
    exact ⟨_,_,trim_adj hu x,trim_adj hv y,(first_bound _ _ hy).trans ht,(other_bound _ _ hx).trans ht,h⟩
  have hh : 0 ≤ b := by linarith
  exact ⟨0,0,isHermitian_zero,isHermitian_zero,by simpa using hh,by simpa using hh,by
    simpa [combine] using hl.trans h⟩

theorem search_value (h₁ : Window L R c) (h₂ : Window N S d)
    (E : Energy (A × B)) (G : Energy C)
    (x : X) (y : Y) (idx : List (Axis X Y)) (hi : ∀ i,i ∈ idx)
    (hb : 2*radius (outside L N) (center R S) E G ≤ b)
    (hh : 0 < h) (hh' : h ≤ 1)
    (hstep : Fintype.card (Axis X Y)*(2*(6*b)*((2+6)*h)) ≤ 1)
    (hn : b < n*h^2)
    (s : Counts (Axis X Y) → ℤ)
    (hs : NearScore (outside L N) (center R S) x y h (2*b+1) s) :
    let v := (minimizes idx s n).1
    ‖windowL x h v‖ ≤ 2*b ∧ ‖windowR y h v‖ ≤ 2*b ∧
      loss (outside L N) (center R S) (combine (windowL x h v) (windowR y h v)) ≤
        pressure (shared (outside L N) (center R S)) + (c+d+1) := by
  obtain ⟨U,V,hu,hv,hU,hV,he⟩ := choose_pair h₁ h₂ E G hb
  have hz := radius_nonneg (outside L N) (center R S) E G
  obtain ⟨ha,hb',hc⟩ := optimize (outside_h h₁.1 h₂.1) (center_h h₁.2.1 h₂.2.1)
    E G x y idx hi hh hh' (by linarith) hstep hn s hs hu hv hU hV
  exact ⟨ha,hb',hc.trans (by rw [← add_assoc];exact add_le_add he le_rfl)⟩


end JointAreaLaws.Search
