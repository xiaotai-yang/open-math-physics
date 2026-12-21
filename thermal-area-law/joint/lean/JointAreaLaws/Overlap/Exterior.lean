import JointAreaLaws.Overlap.Monotone
import JointAreaLaws.Plane.Corner
import JointAreaLaws.Matching

/-! The canonical exterior region contains every witness separated by at least r. In a corner square the point immediately r steps above it realizes the exact separation. -/
noncomputable section
namespace JointAreaLaws.Overlap
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {D d r k : ℕ} (Λ : Box D d) (A : Λ.Region)
def exterior (Λ : Box D d) (A : Λ.Region) (r : ℕ) :=
  univ.filter fun y => ∀ x ∈ A,r ≤ Λ.distance x y

@[simp] theorem exterior_mem (y : Λ.Point) :
    y ∈ exterior Λ A r ↔ ∀ x ∈ A,r ≤ Λ.distance x y :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem away (hr : 1 ≤ r) : Disjoint A (exterior Λ A r) := by
  refine disjoint_left.mpr fun i hi hy => ?_
  have hh := (exterior_mem _ _ _).mp hy i hi;rw [Box.distance_self] at hh;omega

variable {Λ A} {Z : Λ.Region}
theorem exterior_gap (hg : Λ.Gap A Z r) : Λ.Gap A (exterior Λ A r) r := by
  obtain ⟨x,hx,y,hy,he⟩ := hg.1
  exact ⟨⟨x,hx,y,(exterior_mem _ _ _).mpr (fun _ h => hg.2 _ h _ hy),he⟩,
    fun _ h _ hy => (exterior_mem _ _ _).mp hy _ h⟩

theorem compare (ρ : State Λ.Config) (hr : 1 ≤ r)
    (h : ∀ x ∈ A,∀ y ∈ Z,r ≤ Λ.distance x y) :
    Λ.cmi ρ A Z ≤ Λ.cmi ρ A (exterior Λ A r) :=
  enlarge ρ (away _ _ hr) fun _ hy => (exterior_mem _ _ _).mpr fun _ hx => h _ hx _ hy

theorem smaller (ρ : State Λ.Config) (hr : 1 ≤ r) (hk : r ≤ k)
    (hg : Λ.Gap A Z k) : Λ.cmi ρ A Z ≤ Λ.cmi ρ A (exterior Λ A r) :=
  compare ρ hr (fun _ hx _ hy => hk.trans (hg.2 _ hx _ hy))

theorem monotone (ρ : State Λ.Config) (hr : 1 ≤ r) (hk : r ≤ k) :
    Λ.cmi ρ A (exterior Λ A k) ≤ Λ.cmi ρ A (exterior Λ A r) :=
  compare ρ hr (fun _ hx _ hy => hk.trans ((exterior_mem _ _ _).mp hy _ hx))

variable {s : ℕ} (L : Box 2 d)
theorem corner_gap (hx : s ≤ L.side 0) (hy : s+r ≤ L.side 1) :
    L.Gap (L.corner s) (exterior L (L.corner s) r) r := by
  let x := L.point s s hx (by omega)
  let y := L.point s (s+r) hx hy
  have he : y ∈ exterior L (L.corner s) r := by
    apply (exterior_mem ..).mpr
    intro v hv
    have hv' := (L.corner_mem s v).mp hv
    simp only [y,Box.distance_two,Box.point_x,Box.point_y,Nat.dist];omega
  exact ⟨⟨x,by simp [x],y,he,by simp [x,y,Box.distance_two,Nat.dist]⟩,
    fun _ h _ hy => (exterior_mem _ _ _).mp hy _ h⟩

/-- The first draft can use canonical exterior regions, even when its
witness was originally given on a small subset of the exterior. -/
theorem canonical {b : ℝ} (hb : Scales.limit ≤ b) (hr : 1 ≤ r) :
    ∃ (L : Box 2 Plan.dimension) (H : L.Local 1 b) (A : L.Region),
      L.Square A ∧ √b ≤ L.boundary A ∧ (L.boundary A:ℝ) ≤ 6*√b ∧
      L.Gap A (exterior L A r) r ∧ planeRate b Scales.lowerConstant Scales.decayConstant
        Scales.power (L.boundary A) r ≤ L.cmi H.σ A (exterior L A r) := by
  obtain ⟨L,H,A,Z,sq,lo,hi,_,gap,he⟩ := matching_plane hb hr
  exact ⟨L,H,A,sq,by simpa using lo,hi,exterior_gap gap,he.trans (smaller H.σ hr le_rfl gap)⟩


end JointAreaLaws.Overlap
