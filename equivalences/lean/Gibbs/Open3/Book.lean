import Gibbs.Open3.FinitePrice
import Gibbs.Open3.Matching
import Gibbs.Open3.Counting

/-! # A common index for all ordinary logarithms and their restrictions -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Bicolor hiding count
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

open Gas Real
variable {T₀ : ℕ} {g g' : Gas.Parameters d 50 480}

abbrev Index (d : ℕ) := Finset (Flags d)
abbrev area (Q : Index d) := footprint loc Q
def book (Ω : Region d) := clusters loc 50 480 (flags Ω)
def short (Λ : Region d) (N : ℕ) := (book Λ).filter (fun Q => count Q < N)
def long (Λ : Region d) (N : ℕ) := (book Λ).filter (fun Q => N ≤ count Q)
def line (w : Flags d → ℂ) (Q : Index d) := (Gas.term loc 50 w Q).re
def entry (H : Bath Λ) (M : Sensor Λ) (Q : Index d) (U : ListOf d) :=
  line (H.kernel M U) Q - line (H.kernel M ∅) Q

variable {Q : Index d} {N₀ : ℕ} {w w' : Flags d → ℂ}

lemma flags_loc : ∀ x ∈ flags Λ, loc x ∈ Λ := fun _ i => in_flags.mp i

lemma short_sub : short Λ N₀ ⊆ book Λ := filter_subset ..
lemma long_sub : long Λ N₀ ⊆ book Λ := filter_subset ..

lemma divided (Λ : Region d) (N₀ : ℕ) : short Λ N₀ ∪ long Λ N₀ = book Λ := by
  ext Q
  simp only [short,long,mem_union,mem_filter]
  grind

lemma separate (Λ : Region d) (N₀ : ℕ) : Disjoint (short Λ N₀) (long Λ N₀) :=
  disjoint_left.mpr fun _ i j => (mem_filter.mp i).2.not_ge (mem_filter.mp j).2

lemma area_sub (i : Q ∈ book Λ) : area Q ⊆ Λ := footprint_in flags_loc i

lemma flat_flags (i : Q ∈ book Λ) : flat Q ⊆ flags Λ := flat_sub (mem_chunks.mp i).1

lemma cell_in (u : A ⊆ flat Q) : cell A ⊆ area Q := image_mono loc u

lemma book_small (i : Q ∈ book Λ) : Small (area Q) (530*count Q) := spread i

lemma short_width (i : Q ∈ short Λ (T₀*(n+1))) : Small (area Q) (band T₀ n) :=
  fun _ u _ v => (book_small (short_sub i) _ u _ v).mono
    (Nat.mul_le_mul_left _ (mem_filter.mp i).2.le)

lemma long_width (i : Q ∈ book Λ) (T₀ : ℕ) : Small (area Q) (radius T₀ * count Q) :=
  fun _ u _ v => (book_small i _ u _ v).mono
    (Nat.mul_le_mul_right _ (by unfold radius;omega))

lemma restrict_book (i : Ω ⊆ Λ) : book Ω = (book Λ).filter fun Q => area Q ⊆ Ω := by
  rw [book,Gas.restrict (flags_mono i)]
  exact filter_congr fun Q _ => flags_iff

lemma line_eq (h : ∀ A ⊆ flat Q, w A = w' A) : line w Q = line w' Q :=
  congrArg Complex.re (term_congr h)

lemma Regular.valid (r : Regular H) (m : Simple M) (u : Fits H M g.activity) (U : ListOf d) :
    Valid loc g (flags Λ) (H.kernel M U) :=
  ⟨r.splits m U,u.bound U,H.unit _ U m.unit⟩

lemma line_bound (t : Valid loc g (flags Λ) w) (i : Q ∈ book Λ) :
    |line w Q| ≤ g.majorant Q :=
  (Complex.abs_re_le_norm _).trans (t.bound (sparse _) i)

lemma entry_bound (r : Regular H) (m : Simple M) (u : Fits H M g.activity)
    (i : Q ∈ book Λ) (U : ListOf d) :
    |H.entry M Q U| ≤ 2 * g.majorant Q := by
  rw [entry,two_mul]
  exact (abs_sub ..).trans (add_le_add (line_bound (r.valid m u _) i)
    (line_bound (r.valid m u _) i))

lemma log_small (r : Regular H) (m : Simple M) (u : Fits H M g.activity) (U : ListOf d) :
    log ‖H.small M U‖ = ∑ Q ∈ book Λ, line (H.kernel M U) Q :=
  g.real_bound (sparse _) (r.splits m U) (u.bound U) (H.unit _ _ m.unit)

lemma small_ne (r : Regular H) (m : Simple M) (u : Fits H M g.activity) (U : ListOf d) :
    H.small M U ≠ 0 := by
  unfold small
  rw [← (r.valid m u U).exp (sparse _)]
  exact Complex.exp_ne_zero _

lemma ratio (r : Regular H) (m : Simple M) (u : Fits H M g.activity) (U : ListOf d) :
    exp (∑ Q ∈ book Λ, H.entry M Q U) = ‖H.small M U‖ / ‖H.small M ∅‖ := by
  unfold entry
  rw [sum_sub_distrib,← log_small r m u U,← log_small r m u ∅,
    exp_sub,exp_log (norm_pos_iff.mpr (small_ne r m u U)),
    exp_log (norm_pos_iff.mpr (small_ne r m u ∅))]

lemma full_eq (r : Regular H) (m : Simple M) (u : Fits H M g.activity) :
    Optional.full (fun U => ‖H.cost U‖) (H.entry M) (book Λ) = H.gain M := by
  funext U
  rw [Optional.full,ratio r m u]
  rfl

end Bath
end Gibbs.Open3
