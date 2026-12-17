import Gibbs.Sheet.Diagonal
import Gibbs.Open3.Fields

/-! # Interactions built from local violation indicators -/
noncomputable section
open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y E F : Region d} {x : Site d}
  {V D : Interaction d} {K J : ℝ}

def Diagonal (D : Interaction d) := ∀ X, ∃ f, D X = diagonal f

lemma Diagonal.add (a : Diagonal D) (b : Diagonal V) : Diagonal (D + V) := by
  intro X
  obtain ⟨f,h⟩ := a X
  obtain ⟨g,k⟩ := b X
  exact ⟨f+g,by rw [Pi.add_apply,h,k,diagonal_add];rfl⟩

lemma Diagonal.term_eq (a : Diagonal D) (i : X ⊆ Λ) : ∃ f, term Λ D X = diagonal f := by
  obtain ⟨f,h⟩ := a X
  rw [Gibbs.term_eq i,h,localOp_diagonal]
  exact ⟨_,rfl⟩

lemma Diagonal.commute (a : Diagonal D) (i : X ∈ supports Λ) (j : Y ∈ supports Λ) :
    Commute (term Λ D X) (term Λ D Y) := by
  obtain ⟨_,h⟩ := a.term_eq (mem_supports.mp i).2
  obtain ⟨_,g⟩ := a.term_eq (mem_supports.mp j).2
  rw [h,g,Commute,SemiconjBy,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext; exact mul_comm _ _

lemma single_form {f : Bits X → ℂ} : Diagonal (Assembly.single X (diagonal f)) := by
  intro Y
  by_cases h : Y = X
  · subst Y
    exact ⟨_,Assembly.at_support _⟩
  rw [Assembly.away h]
  exact ⟨fun _ => 0,diagonal_zero.symm⟩

theorem make_diagonal {ι : Type} [Fintype ι] {U : ι → Region d}
    {A : ∀ i, Op (Bits (U i))} (b : ∀ i, ∃ f, A i = diagonal f) :
    Diagonal (Assembly.make U A) := by
  intro X
  have t (i : ι) : ∃ f, Assembly.single (U i) (A i) X = diagonal f := by
    obtain ⟨_,e⟩ := b i
    rw [e]
    exact single_form X
  choose f g using t
  rw [Assembly.make,Finset.sum_apply]
  simp_rw [g]
  exact ⟨_,sum_diagonal _ _⟩

abbrev Alarm (d : ℕ) := ∀ Λ : Region d, Bits Λ → Site d → Prop
variable {U : Site d → Region d} {a : Alarm d}

def localAlarm (U : Site d → Region d) (a : Alarm d) (K : ℝ) (x : Site d) :
    Op (Bits (U x)) :=
  diagonal fun s => ((if a (U x) s x then K else 0 : ℝ) : ℂ)

def charges (E : Region d) (U : Site d → Region d) (a : Alarm d) (K : ℝ) : Interaction d :=
  Assembly.make (fun i : E => U i) (fun i => localAlarm U a K i)

lemma charges_diagonal : Diagonal (charges E U a K) :=
  make_diagonal fun _ => ⟨_,rfl⟩

lemma charges_herm : HermitianOn Λ (charges E U a K) :=
  Assembly.hermitian _ _ (fun _ => real_diagonal _) _

lemma charges_range (l : ∀ x ∈ E, Small (U x) 2) : RangeOn Λ (charges E U a K) 2 :=
  Assembly.finite_range _ _ (fun i => l _ i.property) _

lemma charges_bound (j : |K| ≤ J)
    (v : ∀ y : Site d, (univ.filter fun i : E => y ∈ U i).card ≤ k) :
    Incident Λ (charges E U a K) (k*J) := by
  have t := (abs_nonneg _).trans j
  apply Assembly.incident _ _ t _ v
  intro i
  apply norm_diagonal_bound t
  intro s
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · exact j
  simpa using t

end Gibbs.Open3
