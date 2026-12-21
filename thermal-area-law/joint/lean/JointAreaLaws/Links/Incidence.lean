import JointAreaLaws.Links.Network

/-! Incidence estimates for the disturbance of shared controls. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs CkgGap Matrix Real Finset
open scoped Matrix.Norms.L2Operator Kronecker
set_option maxHeartbeats 600000

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Nonempty X]

omit [Nonempty X] in
theorem Ends.clear_one (F : Ends X) : F.Clear 1 := ⟨Commute.one_left _,Commute.one_left _⟩

def Ends.Remote (F G : Ends X) := F.Clear G.A.op ∧ F.Clear G.B.op

omit [Nonempty X] in
theorem Ends.Remote.target {F G : Ends X} (h : F.Remote G) (w : ℝ) : F.Clear (G.target w) :=
  (show F.Clear (G.A.op * G.B.op) from
    ⟨h.1.1.mul_left h.2.1,h.1.2.mul_left h.2.2⟩).smul _

theorem Ends.target_norm (F : Ends X) (w : ℝ) : ‖F.target w‖ = |w| := by
  rw [Ends.target,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    show ‖F.A.op * F.B.op‖ = 1 from opNorm_unitary (mul_mem F.A.unit F.B.unit),mul_one]

theorem term_bound (A : Control X) (M : Op Y) (h : ‖M‖ ≤ 1) (w : ℝ) :
    ‖(w:ℂ) • (A.op ⊗ₖ M)‖ ≤ |w| := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have he : ‖A.op ⊗ₖ M‖ ≤ ‖A.op‖ * ‖M‖ := op_kron_le _ _
  rw [A.norm,one_mul] at he
  exact mul_le_of_le_one_right (abs_nonneg _) (he.trans h)

theorem Line.strength_abs {n : ℕ} (G : Line n) (w : ℝ) :
    |G.strength w| = Line.coupling n w := by
  rw [← sq_eq_sq₀ (abs_nonneg _) (Line.coupling_nn _ _),sq_abs,G.strength_sq]

namespace Network
variable (L : Network I X) {t : ℝ} {i j : I} {s : Finset I}

omit [Fintype I] [Nonempty X] in
theorem remote_switch (h : (L.F i).Remote (L.F j)) (s : Finset I) (t : ℝ) :
    (L.ends s i).Clear (L.switch t s j) := by
  rw [switch]
  apply Ends.Clear.smul
  split
  · rename_i hj
    exact ((L.F i).clear_one.kron _).add
      (((h.1.kron _).smul _).add ((h.2.kron _).smul _))
  simp only [ends,Ends.target_lift]
  exact (h.target _).lift _

omit [Fintype I] in
theorem near_live (hj : j ∈ s) (i : I) :
    (L.ends s i).Near (L.live hj) (2*Line.coupling (L.n j) (L.w j)) := by
  let G := L.line j
  let c := Line.coupling (L.n j) (L.w j)
  have hA := term_bound (L.F j).A _ ((embed_norm (coordinate L.path hj) _).trans_eq (G.inlet_norm)) c
  have hB := term_bound (L.F j).B _ ((embed_norm (coordinate L.path hj) _).trans_eq (G.outlet_norm))
    (G.strength (L.w j))
  rw [Line.strength_abs] at hB
  rw [abs_of_nonneg (Line.coupling_nn _ _)] at hA
  unfold live
  have hU := ((L.F i).clear_one.kron (coordinate L.path hj G.D.H.mat)).near
  exact (hU.add ((Ends.near_norm _ hA).add (Ends.near_norm _ hB))).mono
    (by linarith)

def amplitude (t : ℝ) (i : I) := t*(|L.w i|+2*Line.coupling (L.n i) (L.w i))

omit [Fintype I] [DecidableEq I] [Nonempty X] in
theorem amplitude_nn (ht : 0 ≤ t) (i : I) : 0 ≤ L.amplitude t i :=
  mul_nonneg ht (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Line.coupling_nn _ _)))

omit [Fintype I] in
theorem near_switch (ht : 0 ≤ t) (s : Finset I) (i j : I) :
    (L.ends s i).Near (L.switch t s j) (L.amplitude t j) := by
  rw [switch,amplitude]
  apply Ends.Near.smul _ _ ht
  split
  · exact (L.near_live _ i).mono (le_add_of_nonneg_left (abs_nonneg _))
  apply Ends.near_norm
  rw [Ends.target_norm]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Line.coupling_nn _ _))

theorem nearby (ht : 0 ≤ t) {b r : ℝ} (s : Finset I) (i : I) (J : Finset I)
    (hb : (L.F i).Near L.base b)
    (hc : ∀ j,j ∉ J → (L.F i).Remote (L.F j))
    (hr : b + ∑ j ∈ J,L.amplitude t j ≤ r) :
    (L.ends s i).Near (L.remainder t s i) r := by
  let f (j : I) := if j ∈ J then L.amplitude t j else 0
  have hn (j) (_ : j ∈ univ.erase i) : (L.ends s i).Near (L.switch t s j) (f j) := by
    unfold f
    split
    · exact L.near_switch ht _ _ _
    exact (L.remote_switch (hc _ ‹_›) _ _).near
  apply ((hb.lift _).add (Ends.near_sum _ _ _ hn)).mono
  apply le_trans _ hr
  refine add_le_add le_rfl ?_
  have hnn (j) : 0 ≤ f j := by unfold f;split;exact L.amplitude_nn ht _;exact le_rfl
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hnn j)).trans_eq ?_
  simp [f]

end Network
end JointAreaLaws.Wire
