import Gibbs.Geometry.Local
import Gibbs.Geometry.Cubes

/-!
# Interactions and their open restrictions

The interaction is a table on finite supports. Passing to a subcube keeps
that table and changes the summation domain. A scalar on the empty set is
omitted. No simultaneous diagonalization, homogeneity or nesting is assumed.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {d : ℕ}

abbrev Interaction (d : ℕ) := (X : Region d) → Op (Bits X)

def supports (Λ : Region d) := Λ.powerset.erase ∅

variable {Λ Q X I : Region d} {D V : Interaction d} {R S : ℕ} {J K : ℝ}

lemma mem_supports : X ∈ supports Λ ↔ X.Nonempty ∧ X ⊆ Λ := by
  simp only [supports, mem_erase, mem_powerset, nonempty_iff_ne_empty]

lemma supports_mono (h : Q ⊆ Λ) : supports Q ⊆ supports Λ :=
  erase_subset_erase _ (powerset_mono.mpr h)

def HermitianOn (Λ : Region d) (D : Interaction d) :=
  ∀ X ∈ supports Λ, (D X).IsHermitian

def RangeOn (Λ : Region d) (D : Interaction d) (R : ℕ) :=
  ∀ X ∈ supports Λ, D X ≠ 0 → Small X R

def Incident (Λ : Region d) (D : Interaction d) (J : ℝ) :=
  ∀ x ∈ Λ, ∑ X ∈ supports Λ, (if x ∈ X then ‖D X‖ else 0) ≤ J

lemma HermitianOn.restrict (h : HermitianOn Λ D) (u : Q ⊆ Λ) : HermitianOn Q D :=
  fun _ hx => h _ (supports_mono u hx)

lemma RangeOn.restrict (h : RangeOn Λ D R) (u : Q ⊆ Λ) : RangeOn Q D R :=
  fun _ hx => h _ (supports_mono u hx)

lemma Incident.restrict (h : Incident Λ D J) (u : Q ⊆ Λ) : Incident Q D J := by
  intro x hx
  exact (sum_le_sum_of_subset_of_nonneg (supports_mono u)
    (by intro i hi hn; split <;> simp)).trans (h x (u hx))

lemma HermitianOn.add (h : HermitianOn Λ D) (k : HermitianOn Λ V) :
    HermitianOn Λ (D+V) := fun _ hx => (h _ hx).add (k _ hx)

lemma RangeOn.add (h : RangeOn Λ D R) (k : RangeOn Λ V S) : RangeOn Λ (D+V) (max R S) := by
  intro X hx hn x ax y ay
  by_cases hd : D X = 0
  · have hv : V X ≠ 0 := by simpa [hd] using hn
    exact (k X hx hv x ax y ay).mono (le_max_right _ _)
  · exact (h X hx hd x ax y ay).mono (le_max_left _ _)

lemma Incident.add (h : Incident Λ D J) (k : Incident Λ V K) : Incident Λ (D+V) (J+K) := by
  intro x hx
  apply le_trans _ (add_le_add (h x hx) (k x hx))
  rw [← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  by_cases a : x ∈ X
  · simp only [a, if_true, Pi.add_apply]
    exact norm_add_le _ _
  · simp [a]

def term (Λ : Region d) (D : Interaction d) (X : Region d) : Op (Bits Λ) :=
  if h : X ⊆ Λ then localOp h (D X) else 0

def total (Λ : Region d) (D : Interaction d) : Op (Bits Λ) :=
  ∑ X ∈ supports Λ, term Λ D X

lemma term_eq (h : X ⊆ Λ) : term Λ D X = localOp h (D X) := dif_pos h

lemma term_bound (Λ : Region d) (D : Interaction d) (X : Region d) :
    ‖term Λ D X‖ ≤ ‖D X‖ := by
  by_cases h : X ⊆ Λ
  · rw [term_eq h]
    exact localOp_norm _ _
  · simp [term, h]

lemma total_add (Λ : Region d) (D V : Interaction d) :
    total Λ (D+V) = total Λ D + total Λ V := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X hx => ?_
  have a := (mem_supports.mp hx).2
  rw [term_eq a, term_eq a, term_eq a, Pi.add_apply, map_add]

lemma HermitianOn.total (h : HermitianOn Λ D) : (Gibbs.total Λ D).IsHermitian := by
  rw [IsHermitian, Gibbs.total, conjTranspose_sum]
  refine sum_congr rfl fun X hx => ?_
  rw [term_eq (mem_supports.mp hx).2]
  exact (embed_hermitian _ (h X hx)).eq

/-- Re-inserting the restricted matrix gives exactly the terms supported inside Q. -/
lemma total_restrict (u : Q ⊆ Λ) (D : Interaction d) :
    localOp u (total Q D) = ∑ X ∈ supports Q, term Λ D X := by
  rw [total, map_sum]
  refine sum_congr rfl fun X hx => ?_
  have a := (mem_supports.mp hx).2
  rw [term_eq a, term_eq (a.trans u), localOp_trans]

lemma Incident.budget (h : Incident Λ D J) (hI : I ⊆ Λ) (S : Finset (Region d))
    (u : S ⊆ supports Λ) (meet : ∀ X ∈ S, ¬Disjoint X I) :
    ∑ X ∈ S, ‖D X‖ ≤ J * I.card := by
  let f := fun X : Region d => fun x : Site d => if x ∈ X then ‖D X‖ else 0
  have p (X : Region d) (x : Site d) : 0 ≤ f X x := by unfold f; split <;> simp
  calc
    _ ≤ ∑ X ∈ S, ∑ x ∈ I, f X x := by
      refine sum_le_sum fun X hx => ?_
      obtain ⟨x,hx',hi⟩ := not_disjoint_iff.mp (meet X hx)
      have a := single_le_sum (f := f X) (fun x _ => p _ x) hi
      simpa only [f, hx', if_true] using a
    _ = ∑ x ∈ I, ∑ X ∈ S, f X x := sum_comm
    _ ≤ ∑ _x ∈ I, J := sum_le_sum fun x hx =>
      (sum_le_sum_of_subset_of_nonneg u (fun X _ _ => p X x)).trans (h _ (hI hx))
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

lemma Incident.norm_sum (h : Incident Λ D J) (hI : I ⊆ Λ) (S : Finset (Region d))
    (u : S ⊆ supports Λ) (meet : ∀ X ∈ S, ¬Disjoint X I) :
    ‖∑ X ∈ S, term Λ D X‖ ≤ J * I.card :=
  (norm_sum_le _ _).trans ((sum_le_sum fun X _ => term_bound Λ D X).trans
    (h.budget hI S u meet))

theorem Incident.norm_total (h : Incident Λ D J) : ‖total Λ D‖ ≤ J * Λ.card := by
  apply h.norm_sum (Subset.refl _) _ (Subset.refl _)
  intro X hx
  obtain ⟨⟨x,a⟩,b⟩ := mem_supports.mp hx
  exact not_disjoint_iff.mpr ⟨x,a,b a⟩

end Gibbs
