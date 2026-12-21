import JointAreaLaws.Distill.Kets

/-!
A finite LOCC protocol is specified by its failure probability as a
function of a pure input amplitude. Both parties apply local instruments
and broadcast their (finite) outcomes before choosing the continuation.
No branch is discarded. The terminal test is the complement of the
maximally entangled projector, evaluated only to score the protocol.
-/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

inductive LOCC (O : Type) [Fintype O] [DecidableEq O] :
    {A B : Type} → [Fintype A] → [Fintype B] → (Vec A B → ℝ) → Prop
  | stop : LOCC O (fun v : Vec O O => mass (rest v))
  | round {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      [Fintype I] [Fintype J] (P : Instrument A C I) (Q : Instrument B D J)
      (f : I × J → Vec C D → ℝ) (h : ∀ i,LOCC O (f i)) :
      LOCC O (fun v : Vec A B => ∑ i,f i (P.both Q i v))

namespace LOCC
variable {A B C D O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]
  [Fintype C] [Fintype D] {f : Vec A B → ℝ}

theorem nn (h : LOCC O f) (v : Vec A B) : 0 ≤ f v := by
  induction h with
  | stop => exact mass_nn _
  | round P Q g h ih => exact sum_nonneg fun i _ => ih i _

variable [Nonempty O]

theorem le (h : LOCC O f) (v : Vec A B) : f v ≤ mass v := by
  induction h with
  | stop => exact (le_add_of_nonneg_right (by positivity)).trans_eq (rest_loss v)
  | round P Q g h ih => exact (sum_le_sum fun i _ => ih i _).trans_eq (P.both_total Q v)

theorem zero (h : LOCC O f) : f 0 = 0 := le_antisymm ((h.le _).trans_eq mass_zero) (h.nn _)

/-- The kernel of a zero-error protocol is a subspace. In particular,
the same protocol works on coherent superpositions of all correctable
errors without any classical assumption about the noise. -/
theorem erase (h : LOCC O f) (v w : Vec A B) (c : ℂ) (hw : f w = 0) :
    f (v+c • w) = f v := by
  induction h with
  | stop =>
    have hh : rest w = 0 := by
      by_contra he; exact (mass_pos he).ne' hw
    have he := sub_eq_zero.mp hh
    change mass (rest (v+c • w)) = _
    rw [he,smul_smul,rest_add]
  | round P Q g h ih =>
    have hh := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun i => g i (P.both Q i w)) (fun i _ => (h i).nn _)).mp hw
    refine sum_congr rfl fun i hi => ?_
    rw [Instrument.both_add]
    exact ih i _ _ (hh i hi)

theorem scaled (h : LOCC O f) (w : Vec A B) (c : ℂ) (hw : f w = 0) :
    f (c • w) = 0 := by simpa [h.zero] using h.erase 0 w c hw

theorem erase_sum {U : Type} (h : LOCC O f) (v : Vec A B) (s : Finset U)
    (w : U → Vec A B) (hw : ∀ i ∈ s,f (w i) = 0) :
    f (v + ∑ i ∈ s,w i) = f v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm (w i),← add_assoc]
    have e := h.erase (v + ∑ j ∈ s,w j) (w i) 1 (hw i (mem_insert_self _ _))
    rw [one_smul] at e
    exact e.trans (ih fun j hj => hw j (mem_insert_of_mem hj))

omit [Nonempty O] in
theorem transform {g : Vec C D → ℝ} (h : LOCC O g)
    (P : Instrument A C Unit) (Q : Instrument B D Unit) :
    LOCC O (fun v : Vec A B => g (P.both Q ((),()) v)) := by
  simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using LOCC.round P Q (fun _ => g) (fun _ => h)

omit [Nonempty O] in
theorem reindex {g : Vec C D → ℝ} (h : LOCC O g) (e : C ≃ A) (l : D ≃ B) :
    LOCC O (fun v : Vec A B => g (fun z => v (e z.1,l z.2))) :=
  h.transform (Instrument.perm e) (Instrument.perm l)

theorem fallback (A B O : Type) [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]
    [Nonempty O] : ∃ g : Vec A B → ℝ, LOCC O g := by
  let o : O := Classical.arbitrary _
  let dump (X : Type) [Fintype X] : Instrument X O X :=
    { op := fun i => Instrument.linear (fun v j => if j=o then v i else 0) (by
        intro v w c;funext j;by_cases h : j=o <;> simp [h])
      total := by
        intro v
        refine sum_congr rfl fun i _ => ?_
        change mass (fun j : O => if j=o then v i else 0) = _
        simp [mass,apply_ite] }
  exact ⟨_,LOCC.round (dump A) (dump B) (fun _ v => mass (rest v)) (fun _ => .stop)⟩
end LOCC
end JointAreaLaws.Distill
