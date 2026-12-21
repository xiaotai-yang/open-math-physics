import JointAreaLaws.Distill.TestBit
import JointAreaLaws.Distill.Pool

/-! Observe selected bit or phase labels. Subsequent choices may
depend on the observed string. At the end use only untested slots. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Screen
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Nonempty O]

abbrev Pattern (I : Type) := I → Option Bool
def tested (a : Pattern I) := univ.filter fun i => a i ≠ none
def basis (a : Pattern I) (i : I) := (a i).getD false

def record (a : Pattern I) (s : Finset I) (u : Str I) (e : Label I) : Str I :=
  fun i => if i ∈ s then value (basis a i) e i else u i

def results (a : Pattern I) (e : Label I) := record a (tested a) 0 e

omit [Fintype I] in
theorem record_insert (a : Pattern I) (s : Finset I) (u : Str I) (e : Label I) (j : I) :
    record a s (Function.update u j (value (basis a j) e j)) e = record a (insert j s) u e := by
  funext i
  by_cases h : i=j
  · subst i;simp [record]
  simp [record,h]

omit [Fintype I] in
theorem value_perturb (a : Pattern I) (j i : I) (e : Label I) :
    value (basis a i) (perturb (basis a j) j e) i = value (basis a i) e i := by
  by_cases hi : i=j
  · subst i;cases h : basis a j <;> rfl
  cases hx : basis a j <;> cases hy : basis a i <;> simp [value,perturb,toggle,delta,hi]

omit [Fintype I] in
theorem record_perturb (a : Pattern I) (s : Finset I) (u : Str I) (e : Label I) (j : I) :
    record a s u (perturb (basis a j) j e) = record a s u e := by
  funext i; simp only [record,value_perturb]

theorem learn (a : Pattern I) (s : Finset I) (G : Str I → Label I → Prop)
    (h : ∀ u,Corrects O (G u))
    (hs : ∀ j ∈ s,∀ u e,G u e → G u (perturb (basis a j) j e)) (u : Str I) :
    Corrects O (fun e => G (record a s u e) e) := by
  induction s using Finset.induction_on generalizing u with
  | empty =>
    have hz : ∀ e,record a ∅ u e=u := fun _ => funext fun _ => if_neg (notMem_empty _)
    simpa only [hz] using (show Corrects O (fun e => G u e) from h u)
  | @insert j s hj ih =>
    let g (b : B2) (e : Label I) := G (record a s (Function.update u j b) e) e
    have ho (b) : Corrects O (g b) :=
      ih (fun i hi => hs i (mem_insert_of_mem hi)) _
    have hh := test (basis a j) j g ho (by
      intro b e he
      unfold g at *
      rw [record_perturb]
      exact hs j (mem_insert_self _ _) _ _ he)
    simpa only [g,record_insert] using hh

omit [Fintype I] in
theorem clean_perturb (j i : I) (hi : i ≠ j) (mode : Bool) (e : Label I) :
    clean (perturb mode j e) i ↔ clean e i := by
  cases mode <;> simp [clean,perturb,toggle,delta,hi]

omit [Fintype I] in
theorem pass_perturb {S : Finset I} {j : I} (hj : j ∉ S) (mode : Bool) (e : Label I) :
    mistakes S (perturb mode j e) = mistakes S e := by
  unfold mistakes
  congr 1
  exact filter_congr fun i hi => not_congr (clean_perturb j i (by rintro rfl;contradiction) mode e)

theorem adaptive_pool (a : Pattern I) (m : Str I → Finset I)
    (hm : ∀ u,∀ i ∈ m u,a i=none) {t : ℕ} (ht : 0 < t) :
    Corrects (Str (Fin (32*t))) (fun e => good (m (results a e)) t e) := by
  apply learn a (tested a) (fun u => good (m u) t) (fun u => pool _ ht) _ 0
  intro i hi u e he
  have hj : i ∉ m u := fun h => (mem_filter.mp hi).2 (hm u i h)
  unfold good;rw [pass_perturb hj];exact he

end Screen
end JointAreaLaws.Distill
