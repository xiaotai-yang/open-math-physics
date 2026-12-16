import Gibbs.Interval.Strip

/-! # A primitive on the even vertices of a lattice interval -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Interval

local notation "𝔹" => LineValue
variable {I : Line} {x y b : ℤ} {f g : ℤ → 𝔹}

def segment (I : Line) (x : ℤ) := (Icc I.lo I.hi).filter (fun y => I.edge y ∧ y < x)
def primitive (I : Line) (f : ℤ → 𝔹) (x : ℤ) := ∑ y ∈ segment I x, f y

lemma mem_segment : y ∈ segment I x ↔ I.edge y ∧ y < x :=
  ⟨fun p => (mem_filter.mp p).2,
    fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.2.1.le,h.1.2.2.le⟩,h⟩⟩

lemma extend_segment (a : I.edge x) :
    segment I (x+1) = insert x (segment I (x-1)) := by
  ext y
  simp only [mem_insert,mem_segment]
  unfold Line.edge at *
  omega

lemma jump (a : I.edge x) (f : ℤ → 𝔹) :
    primitive I f (x+1) = f x + primitive I f (x-1) := by
  rw [primitive,extend_segment a,sum_insert,primitive]
  exact fun h => by have := (mem_segment.mp h).2; omega

lemma step (a : I.edge x) (f : ℤ → 𝔹) :
    primitive I f (x-1) + primitive I f (x+1) = f x := by
  rw [jump a,add_left_comm,cancel,add_zero]

lemma anchored_step (a : I.edge x) (f : ℤ → 𝔹) :
    primitive I (I.diff f) (x+1) + f (x+1) =
      primitive I (I.diff f) (x-1) + f (x-1) := by
  rw [jump a,diff_at a,add_comm _ (primitive _ _ _),add_assoc,add_assoc,cancel,add_zero]

lemma constant (a : I.vertex x) (q : I.vertex y) (o : x ≤ y)
    (g : ℤ → 𝔹) (h : ∀ z, I.edge z → g (z+1) = g (z-1)) : g y = g x := by
  have k : ∃ n : ℕ, y = x + 2*n := by
    refine ⟨((y-x)/2).toNat,?_⟩
    have := a.1
    have := q.1
    omega
  obtain ⟨n,rfl⟩ := k
  induction n with
  | zero => simp
  | succ n ih =>
    have m : I.edge (x + 2*n + 1) := by
      unfold Line.vertex Line.allows at a q
      unfold Line.edge;omega
    have t := h _ m
    rw [show x + 2 * (↑(n+1) : ℤ) = x + 2*n + 1 + 1 by omega,t,
      show x + 2*n + 1 - 1 = x + 2*n by omega]
    exact ih (by simpa using m.low) (by omega)

lemma telescope (a : I.vertex x) (q : I.vertex y) (f : ℤ → 𝔹) :
    primitive I (I.diff f) x + primitive I (I.diff f) y = f x + f y := by
  have b : primitive I (I.diff f) y + f y = primitive I (I.diff f) x + f x := by
    rcases le_total x y with w|w
    · exact constant a q w (fun k => primitive I (I.diff f) k + f k) (fun _ i => anchored_step i f)
    · exact (constant q a w (fun k => primitive I (I.diff f) k + f k) (fun _ i => anchored_step i f)).symm
  rw [← add_left_inj (f x),add_right_comm,b.symm,add_right_comm,add_right_comm (f x),cancel,cancel]


end Gibbs.Interval
