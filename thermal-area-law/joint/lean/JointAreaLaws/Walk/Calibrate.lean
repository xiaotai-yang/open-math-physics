import JointAreaLaws.Walk.Score

/-! Calibrating retained and removed groups by the actual coordinate walk. Its finite scores satisfy the reset inequalities for a complete left-to-right sweep. -/
noncomputable section
namespace JointAreaLaws.Walk
open Bits Code Finset Gibbs Matrix Real Search
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates Engine Shadow Conditioning Segment
variable {I J A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Format B]
    {X : I → Type} {C : Context I} {L : ℕ} {D : Context J} {f : J → I}
namespace Board
variable {S : Board C L A X B} {m : ℕ} {i : I} {W : S.Requests}
namespace Interval
variable (R : S.Interval i m)

def slack (S : Board C L A X B) (i : I) :=
  tax ((S.a i).Register A) (S.a i).weight *
    exp (Grouped.charge A ((S.a i).Inner A) ((S.a i).link (S.b i)) (S.a i).u)

def measure (R : S.Interval i m) (v : S.State i m) :=
  Conditioning.weight R.grouped.line (S.a i).weight (S.fields v)

def chosen (R : S.Interval i m) (W : S.Requests) (v : S.State i m) (j : Fin m) :=
  Walk.state (menu (order S.e (S.a i))) (R.score W v j) (S.a i).steps

theorem split (v : S.State i m) (j : Fin m) :
    Splittable R.grouped.line (S.a i).weight (S.config i).bound
      (Grouped.charge A ((S.a i).Inner A) ((S.a i).link (S.b i)) (S.a i).u)
      (S.fields v) j :=
  R.grouped.splits (S.a i).weight_pos (by have := (S.a i).wide;omega)
    (S.a i).ku ((S.ha i).radius (S.pos i)) (fields_h v) j

theorem allowed (h : S.Reader W) (v : S.State i m) (j : Fin m) {u : (S.a i).Index A}
    (hu : Asked (menu (order S.e (S.a i))) (R.score W v j) (S.a i).steps u) :
    Allowed S.e (S.a i) (S.b i) u :=
  ⟨hu.bound,eligible (S.settings i) (S.a i).weight_pos (R.split v j) (R.queries h v j) hu⟩

theorem single (h : S.Reader W) (v : S.State i m) (j : Fin m) :
    Stable S.e (S.a i) (S.b i) (R.chosen W v j) ∧
    Flags.Reset j (R.measure v)
      (Conditioning.weight R.grouped.line (S.a i).weight
        (Function.update (S.fields v) j ((S.config i).fields (R.chosen W v j)))) (slack S i) := by
  have hu := Params.single (S.settings i) (S.a i).weight_pos le_rfl
    (R.split v j) (R.queries h v j)
  exact ⟨⟨state_bound _ _ _,hu.2.1⟩,hu.2.2⟩

def result (h : S.Reader W) (v : S.State i m) (j : Fin m) : S.Choice i :=
  ⟨R.chosen W v j,(R.single h v j).1.allowed⟩

def update (h : S.Reader W) (v : S.State i m) (j : Fin m) :=
  Function.update v j (R.result h v j)

theorem rule (h : S.Reader W) :
    Flags.Rule R.measure S.good (R.update h) (slack S i) := by
  refine ⟨(mul_pos (tax_pos _ (S.a i).weight_pos) (exp_pos _)).le,
    fun v _ F => weight_nn _ _ _ _,?_,?_⟩
  · intro v hv j k
    unfold update
    by_cases he : k = j
    · subst k;rw [Function.update_self];exact (R.single h v j).1
    rw [Function.update_of_ne he];exact hv k
  intro v _ j
  have he : R.measure (R.update h v j) = Conditioning.weight R.grouped.line (S.a i).weight
        (Function.update (S.fields v) j ((S.config i).fields (R.chosen W v j))) := by
    rw [measure,update,fields_update];rfl
  rw [he]
  exact (R.single h v j).2

def pass (h : S.Reader W) (v : S.State i m) :=
  (List.finRange m).foldl (R.update h) v
def round (h : S.Reader W) (v : S.State i m) (k : ℕ) := (R.pass h)^[k] v
def optimize (h : S.Reader W) (v : S.State i m) := R.round h v (S.a i).scans

def calibrated (v : S.State i m) :=
  S.good v ∧ Flags.mass (R.measure v) ≤ (1+(S.a i).tolerance)*R.measure v ∅

theorem optimize_good (h : S.Reader W) {v : S.State i m} (hv : S.good v)
    (hb : Flags.mass (R.measure v) ≤ exp (2*(S.a i).link (S.b i)+2)*R.measure v ∅) :
    R.calibrated (R.optimize h v) := by
  have ht : (List.finRange m).length * slack S i ≤ (S.a i).tolerance/8 := by
    rw [List.length_finRange];exact (S.ha i).penalty (S.cold i) R.limit
  obtain ⟨hu,he,hh⟩ := (R.rule h).optimize (L := List.finRange m) (by simp) hv
    (exp_pos _ : 0 < (S.a i).tolerance) ((S.a i).tolerance_small.trans (by norm_num))
    ht hb ((S.a i).scans_enough (S.cold i))
  rw [← he] at hh
  exact ⟨hu,hh⟩

theorem conclusion {v : S.State i m} (hv : R.calibrated v) :
    (S.a i).Calibrated R.grouped.line (S.b i) (S.fields v) := ⟨hv.1.ready,hv.2⟩

end Interval
end Board


end JointAreaLaws.Walk
