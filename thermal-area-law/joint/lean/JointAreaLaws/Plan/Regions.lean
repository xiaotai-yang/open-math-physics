import JointAreaLaws.Plan.Window

/-! The square and the outer spins. An empty site on the bottom edge realizes the exact distance even when the leads are longer. -/
noncomputable section
namespace JointAreaLaws.Plan
open Tree Clock Equiv Finset Router Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 230000

variable {m n s l r d : ℕ}

def far (s r y : ℕ) (x : Point) := x = (s+r,0) ∨ y ≤ x.2

instance (s r y : ℕ) (x : Point) : Decidable (far s r y x) := by unfold far;infer_instance

def endSet (Λ : Box 2 d) (s r y : ℕ) : Λ.Region :=
    univ.filter (fun z => far s r y (xy z))

theorem end_mem (Λ : Box 2 d) (s r y : ℕ) (x) : x ∈ endSet Λ s r y ↔ far s r y (xy x) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem corner_mem (Λ : Box 2 d) (s : ℕ) (x) : x ∈ Λ.corner s ↔ corner s (xy x) :=
  Λ.corner_mem _ _

theorem far_gap {y : ℕ} (Λ : Box 2 d) (hw : s+r ≤ Λ.side 0) (hy : s+r ≤ y) :
    Λ.Gap (Λ.corner s) (endSet Λ s r y) r := by
  constructor
  · refine ⟨Λ.point s 0 (by omega) (by omega),?_,Λ.point (s+r) 0 hw (by omega),?_,?_⟩
    · simp
    · exact (end_mem _ _ _ _ _).mpr (.inl rfl)
    rw [Box.distance_two];simp [Nat.dist]
  intro a ha b hb
  rw [corner_mem] at ha
  rw [end_mem] at hb
  rw [xy_dist]
  unfold dist Nat.dist
  obtain ⟨h₁,h₂⟩ := ha
  rcases hb with he|he
  · rw [he];dsimp;omega
  omega

theorem far_dis {y : ℕ} (Λ : Box 2 d) (hr : 1 ≤ r) (hy : s+r ≤ y) :
    Disjoint (Λ.corner s) (endSet Λ s r y) := by
  rw [disjoint_left]
  intro x ha hb
  obtain ⟨h₁,h₂⟩ := (corner_mem _ _ _).mp ha
  rcases (end_mem _ _ _ _ _).mp hb with he|he
  · rw [he] at h₁;dsimp at h₁;omega
  omega

def lastY (m s l : ℕ) := row m s m + 1 + l

theorem last_high (m s : ℕ) (hr : r ≤ l) : s+r ≤ lastY m s l := by
  unfold lastY;have := row_gt m s m;omega

theorem outside_data (hn : n+1 ≤ s) (hw : N m*(m+1) ≤ s) (hr : 1 ≤ r)
    (c : Place m n) : ¬far s r (lastY m s l) (pos s c) := by
  rintro (he|he)
  · have hw' : ¬corner s (pos s c) := by rw [he];unfold corner;dsimp;omega
    have h := mt (inside_iff hn hw c).mpr hw'
    rcases c with ⟨⟨x,i|(_|u)⟩,j⟩
    · exact h True.intro
    · exact h True.intro
    have he' : row m s (depth u) = 0 := (Prod.mk.inj he).2
    have := row_gt m s (depth u);omega
  have := pos_limit hn c
  unfold lastY at he;omega

theorem outside_tip (s r : ℕ) (a : Address (Copies m) m) (j : Fin (l+1)) :
    far s r (lastY m s l) (tip s (a,j)) ↔ j = Fin.last l := by
  have hh := tip_height s (a,j)
  change row m s m < row m s m + 1 + j.val at hh
  simp only [far,lastY,tip,Prod.mk.injEq,Fin.ext_iff,Fin.val_last];omega

theorem outside_pin (r l : ℕ) (i : PinAt m n s) :
    ¬corner s (atPin i) ∧ ¬far s r (lastY m s l) (atPin i) := by
  obtain ⟨h₁,h₂⟩ := band_contains i
  refine ⟨fun he => h₁.not_ge he.2,?_⟩
  rintro (he|he)
  · rw [he] at h₁;exact Nat.not_lt_zero _ h₁
  unfold lastY at he;omega

namespace Window
variable (W : Window m n s l r)

def A := W.floor.grid.corner s
def Z := endSet W.floor.grid s r (lastY m s l)

theorem partition (hr : 1 ≤ r) (hl : r ≤ l) : Division W.floor W.A W.Z := by
  refine ⟨far_dis _ hr (last_high _ _ hl),fun c => ?_,fun c => ?_,fun a => ?_,fun a j => ?_⟩
  · exact (corner_mem W.floor.grid s (W.floor.cell c)).trans (inside_iff W.tall W.wide c)
  · exact mt (end_mem W.floor.grid s r (lastY m s l) (W.floor.cell c)).mp
      (outside_data W.tall W.wide hr c)
  · exact mt (corner_mem W.floor.grid s (W.floor.lead a)).mp (tip_out s a)
  exact (end_mem W.floor.grid s r (lastY m s l) (W.floor.lead (a,j))).trans
    (outside_tip s r a j)

theorem extra_out (i) : W.wires.extra.loc i ∉ W.A ∪ W.Z := by
  have he := outside_pin r l i
  intro hi
  rcases mem_union.mp hi with g|g
  · exact he.1 ((corner_mem _ _ _).mp g)
  exact he.2 ((end_mem _ _ _ _ _).mp g)

end Window

end JointAreaLaws.Plan
