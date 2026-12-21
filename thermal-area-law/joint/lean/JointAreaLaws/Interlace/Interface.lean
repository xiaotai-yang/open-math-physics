import JointAreaLaws.Interlace.Frame

/-! Exterior of an interleaved array. All data and routing pins end at or below the final tree level. The selected lead tips are far enough from the square for every shorter distance. -/
noncomputable section
namespace JointAreaLaws.Interlace
open Real Finset Gibbs CkgGap Equiv Tree Clock Router Cells Plan
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n s l D : ℕ}
variable {w r : ℕ} {C : Color m D}

namespace Frame
variable (W : Frame C n s l w)
def A := W.floor.grid.corner s
def Z := univ.filter (fun z : W.floor.grid.Point => Color.line D m s m + l < (z 1).val)

theorem mem (x : W.floor.grid.Point) :
    x ∈ W.Z ↔ Color.line D m s m + l < (x 1).val :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem separate (hr : r ≤ l+1) :
    ∀ x ∈ W.A,∀ y ∈ W.Z,r ≤ W.floor.grid.distance x y := by
  intro x hx y hy
  have ht := (W.floor.grid.corner_mem s x).mp hx
  have hu := (W.mem y).mp hy
  have hv := Color.line_gt D m s m
  rw [Box.distance_two];unfold Nat.dist;omega

theorem partition : Division W.floor W.A W.Z := by
  refine ⟨?_,fun c => ?_,fun c => ?_,fun a => ?_,fun a j => ?_⟩
  · exact disjoint_left.mpr fun x hx hz => by
      have ht := (W.floor.grid.corner_mem s x).mp hx
      have hu := (W.mem x).mp hz;have := Color.line_gt D m s m;omega
  · exact (corner_mem W.floor.grid s (W.floor.cell c)).trans (C.inside W.tall W.wide c)
  · apply mt (W.mem _).mp
    have hv : ((W.floor.cell c) 1).val ≤ Color.line D m s m := C.data_top W.tall c
    omega
  · intro h
    have hh : Color.line D m s m+1+a.2.val ≤ s := ((W.floor.grid.corner_mem s _).mp h).2
    have := Color.line_gt D m s m;omega
  refine (W.mem _).trans ?_
  change Color.line D m s m + l < Color.line D m s m+1+j.val ↔ _
  rw [Fin.ext_iff,Fin.val_last];omega

theorem extra_out (i) : W.wires.extra.loc i ∉ W.A ∪ W.Z := by
  have hv : s < (W.wires.extra.loc i 1).val ∧ (W.wires.extra.loc i 1).val ≤ Color.line D m s m :=
    C.band_contains n s i
  intro h
  rcases mem_union.mp h with h|h
  · exact hv.1.not_ge ((W.floor.grid.corner_mem _ _).mp h).2
  have ht := (W.mem _).mp h;omega

end Frame

open Layers

def names (D s : ℕ) (x : Pixel w) : Finset ℕ :=
  {(x 0).val/D%D,((x 1).val-(s+1))%D}

def colors (D s : ℕ) (x : Pixel w) : Finset (Fin D) :=
  univ.filter fun v => v.val ∈ names D s x

theorem two (D s : ℕ) (x : Pixel w) : (colors D s x).card ≤ 2 := by
  rw [← card_image_of_injective _ Fin.val_injective]
  apply le_trans (card_le_card (t := names D s x) ?_) card_le_two
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp ha).2

theorem colored {x : Pixel w} {v : Fin D}
    (h : (x 0).val/D%D=v.val ∨ ((x 1).val-(s+1))%D=v.val) :
    v ∈ colors D s x := by
  simp only [colors,names,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  exact h.imp Eq.symm Eq.symm

namespace Frame
variable (W : Frame C n s l w)
theorem used (i) : C.index ∈ colors D s (W.floor.location i) := by
  apply colored
  left
  rcases i with a|a
  · exact C.column_tag _
  exact C.column_tag _

theorem pin (i) : C.index ∈ colors D s (W.wires.extra.loc i) :=
  colored (C.colored n s i)

theorem inactive (x : Pixel w) (h : C.index ∉ colors D s x) : W.wires.site.spin x + 1 = 1 := by
  have h₁ : IsEmpty (W.floor.layout.Wires x) :=
    ⟨fun i => h (i.property ▸ W.used i.val)⟩
  have h₂ : IsEmpty (W.wires.extra.Qubits x) :=
    ⟨fun i => h (i.property ▸ W.pin i.val)⟩
  have hv : Fintype.card (W.wires.extra.Word x) = 1 := by
    unfold Extra.Word
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_eq_zero,
      pow_zero,mul_one]
    change Fintype.card (W.floor.layout.Word x) - 1 + 1 = 1
    unfold Plane.Layout.Word
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_eq_zero,pow_zero];rfl
  change Fintype.card (W.wires.extra.Word x) - 1 + 1 = 1
  rw [hv]
end Frame


end JointAreaLaws.Interlace
