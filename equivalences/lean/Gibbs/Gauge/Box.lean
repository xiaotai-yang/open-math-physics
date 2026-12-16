import Gibbs.Gauge.Defect

/-! # A cut of a cubic sample and its inner box -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

abbrev Bans (d : ℕ) := Fin d → ℤ → Prop
def box (b : Bans d) (x : Site d) (a : ℕ) : Box d := fun i => ⟨x i,x i + a,b i⟩
def cap (W : Box d) (z : Site d) (r : ℕ) : Box d := fun i =>
  ⟨max (W i).lo (z i-r),min (W i).hi (z i+r),(W i).ban⟩
def Sparse (b : Bans d) (a : ℕ) :=
  ∀ i x y, b i x → b i y → x < y → x + a ≤ y

variable {b : Bans d} {w : ℕ}

lemma holds (b : Bans d) (x : Site d) (w : ℕ) : Holds (box b x w) (cube x w) :=
  fun _ h => mem_cube.mpr fun i => (h i).allows

lemma sub_cap (W : Box d) (z : Site d) (r : ℕ) : Forms.Sub (cap W z r) W :=
  ⟨fun _ => le_max_left _ _,fun _ => min_le_left _ _,fun _ => rfl⟩

lemma cap_inside (u : Active (cap W z r) x) : Near r z x :=
  fun i => ⟨(le_max_right _ _).trans (u i).allows.1,
    (u i).allows.2.trans (min_le_right _ _)⟩

lemma cap_active (u : Active W x) (q : Near r z x) : Active (cap W z (r+1)) x := by
  intro i
  have p := q i
  rcases u i with ⟨⟨a,h,l⟩,m⟩|⟨a,h,l⟩
  · exact Or.inl ⟨⟨a,max_le h (by omega),le_min l (by omega)⟩,m⟩
  · exact Or.inr ⟨a,max_lt h (by omega),lt_min l (by omega)⟩

lemma cap_single (q : Sparse b w) (u : 2*r < w) :
    Single (cap (box b x w) z r) I := by
  intro i _
  let V := cap (box b x w) z r
  by_cases a : ∃ t, (V i).vertex t ∧ (V i).ban t
  · obtain ⟨t,g,l⟩ := a
    refine ⟨t,?_⟩
    intro y f j
    have d (s) (h : (V i).vertex s) : z i - r ≤ s ∧ s ≤ z i + r :=
      ⟨(le_max_right _ _).trans h.2.1,h.2.2.trans (min_le_right _ _)⟩
    have := d y f
    have := d t g
    rcases lt_trichotomy y t with h|h|h
    · have := q i y t j l h;omega
    · exact h
    · have := q i t y l j h;omega
  · exact ⟨0,fun t h j => (a ⟨t,h,j⟩).elim⟩


end Gibbs.Gauge
