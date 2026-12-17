import Gibbs.Open3.GasScale

/-!
# Connected logarithms for the repository's two-scale polymer graph

One finite summation index contains every term for every induced restriction.
Use count for total mass, including all overlaps of the constituent chunks.
-/
noncomputable section
open Finset Real Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d}
  {S T A : Finset α} {P : Finset (Finset α)} {X : Region d} {a n : ℝ}
  {f w : Finset α → ℂ}

def clusters (loc : α → Site d) (R L : ℕ) (S : Finset α) :=
  chunks (link loc L) (chunks (grid loc R) S)

def count (P : Finset (Finset α)) := ∑ A ∈ P, A.card

def footprint (loc : α → Site d) (P : Finset (Finset α)) := (flat P).image loc

def term (loc : α → Site d) (R : ℕ) (w : Finset α → ℂ) :=
  coeff (gas (grid loc R) w)

omit [DecidableEq α] in
lemma count_eq (P : Finset (Finset α)) : (count P : ℝ) = ∑ A ∈ P, size A := by
  simp only [count,Nat.cast_sum,size]

omit [DecidableEq α] in
lemma count_pos (i : P ∈ clusters loc R L S) : 0 < count P := by
  obtain ⟨u,h⟩ := mem_chunks.mp i
  exact sum_pos (fun _ j => card_pos.mpr (mem_chunks.mp (u j)).2.1) h.1

lemma spread (i : P ∈ clusters loc R L S) :
    Small (footprint loc P) ((R+L)*count P) := by
  intro a e b t
  obtain ⟨x,j,rfl⟩ := mem_image.mp e
  obtain ⟨y,k,rfl⟩ := mem_image.mp t
  obtain ⟨A,v,a⟩ := mem_flat.mp j
  obtain ⟨B,l,b⟩ := mem_flat.mp k
  exact bridge (mem_chunks.mp i).2 (mem_chunks.mp i).1 v l a b

lemma restrict (h : T ⊆ S) :
    clusters loc R L T = (clusters loc R L S).filter fun P => flat P ⊆ T := by
  ext P
  simp only [clusters,mem_filter,mem_chunks]
  constructor
  · rintro ⟨i,j⟩
    refine ⟨⟨?_,j⟩,flat_sub i⟩
    intro C u
    obtain ⟨l,r⟩ := mem_chunks.mp (i u)
    exact mem_chunks.mpr ⟨l.trans h,r⟩
  rintro ⟨⟨i,j⟩,k⟩
  refine ⟨?_,j⟩
  intro C u
  exact mem_chunks.mpr ⟨fun _ t => k (mem_flat.mpr ⟨C,u,t⟩),(mem_chunks.mp (i u)).2⟩

lemma term_congr (h : ∀ U ⊆ flat P, w U = f U) :
    term loc R w P = term loc R f P := by
  apply coeff_congr
  intro T i
  by_cases t : Packed (grid loc R) T
  · rw [gas_of _ t,gas_of _ t]
    exact h _ fun _ j => by
      obtain ⟨A,v,u⟩ := mem_flat.mp j
      exact mem_flat.mpr ⟨A,i v,u⟩
  rw [gas_off _ t,gas_off _ t]

namespace Parameters
variable (g : Parameters d R L)

theorem expansion (h : Sparse loc S) (f : Splits loc R L S w)
    (b : Bound S g.activity w) (e : w ∅ = 1) :
    Complex.exp (∑ P ∈ clusters loc R L S, term loc R w P) = Z w S := by
  have r := g.safe h f b e
  rw [clusters,term,← r.sum,r.exp,Z_gas]

theorem real_bound (h : Sparse loc S) (f : Splits loc R L S w)
    (b : Bound S g.activity w) (e : w ∅ = 1) :
    Real.log ‖Z w S‖ = ∑ P ∈ clusters loc R L S, (term loc R w P).re := by
  rw [← g.expansion h f b e,Complex.norm_exp,Real.log_exp,Complex.re_sum]

theorem incident (h : Sparse loc S) (X : Region d) :
    ∑ P ∈ clusters loc R L S with Reaches (hits loc L X) P,
      g.majorant P * exp (g.a * count P) ≤ g.η * X.card := by
  simp_rw [count_eq]
  exact (incident_bound (g.c.edges h) (fun _ _ => pow_nonneg g.c.s0.le _) g.pos.le
    g.a (hits loc L X)).trans (mul_le_mul_of_nonneg_left (g.c.incident h X) g.pos.le)

theorem tail (h : Sparse loc S) (k : a ≤ g.a) (n : ℝ) (X : Region d) :
    ∑ P ∈ clusters loc R L S with Reaches (hits loc L X) P ∧ n ≤ (count P : ℝ),
      g.majorant P * exp (a * count P) ≤ exp (-(g.a-a)*n) * (g.η * X.card) := by
  simp_rw [count_eq]
  exact (tail_bound (g.c.edges h) (fun _ _ => pow_nonneg g.c.s0.le _) g.pos.le
    _ _ n k (hits loc L X)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (g.c.incident h X) g.pos.le) (exp_pos _).le)

end Parameters
end Gibbs.Open3.Gas
