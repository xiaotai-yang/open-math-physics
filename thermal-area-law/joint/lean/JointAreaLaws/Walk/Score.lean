import JointAreaLaws.Walk.Interval

/-! Evaluating a single candidate from cached intervals. The mathematical extension of the score outside the bounded register is never called by the machine. -/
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

def answer (R : S.Interval i m) (W : S.Requests) (v : S.State i m) (j : Fin m) (w : S.Choice i) :=
  Fold.centered (Fold.weight W i) (Fold.cost S.pool i) (R.prefixList v j) (R.middle j w)
    (R.suffixList v j)

def offset (a : Plan) (A : Type) [Fintype A] := Numeric.taxApprox (a.Register A) a.pen a.size
def integer (a : Plan) (A : Type) [Fintype A] (x : ℚ) :=
  Numeric.query ((2^a.base:ℚ)⁻¹) x (offset a A)

def exactScore (v : S.State i m) (j : Fin m) (w : (S.a i).Index A) :=
  log (Conditioning.no R.grouped.line (S.a i).weight (Function.update (S.fields v) j
    ((S.config i).fields w)) j) - log (tax ((S.a i).Register A) (S.a i).weight)

open scoped Classical in
def score (R : S.Interval i m) (W : S.Requests) (v : S.State i m) (j : Fin m)
    (w : (S.a i).Index A) :=
  if h : Allowed S.e (S.a i) (S.b i) w then
    integer (S.a i) A ((R.answer W v j ⟨w,h⟩).log (S.a i).size)
  else (S.config i).quantize (R.exactScore v j w)

theorem centered (h : S.Reader W) (v : S.State i m) (j : Fin m) (w : S.Choice i) :
    (S.a i).Query (R.grouped.line.energy true (fields_h (Function.update v j w))) {j}
      ((R.answer W v j w).log (S.a i).size) := by
  let x := R.letters (Function.update v j w)
  let U := Fold.join (Fold.weight W i) (Fold.cost S.pool i)
    (Fold.join (Fold.weight W i) (Fold.cost S.pool i)
      (Fold.forward (Fold.weight W i) (Fold.cost S.pool i) (R.prefixList v j))
        (Fold.single _ (R.middle j w))) (Fold.backward (Fold.weight W i)
          (Fold.cost S.pool i) (R.suffixList v j))
  have hu : Fold.correct (Fold.weight W i) (Fold.cost S.pool i)
      (List.ofFn (Fold.mark x {j})) U := by
    unfold x
    rw [R.marked,show R.prefixList v j ++ R.middle j w :: R.suffixList v j =
      (R.prefixList v j ++ [R.middle j w]) ++ R.suffixList v j by simp]
    exact ((Fold.forward_correct _ _ _).join (.single _ _ _)).join (Fold.backward_correct _ _ _)
  exact Fold.Reader.query h (i := i) x {j} (R.line _) R.length R.limit
    (S.pool.legal_fields i x) hu

theorem accurate (h : S.Reader W) (v : S.State i m) (j : Fin m) (w : S.Choice i) :
    |((R.answer W v j w).log (S.a i).size:ℝ) - (offset (S.a i) A:ℝ) - R.exactScore v j w.val| ≤
      (S.config i).mesh^2/2 := by
  have hf := (R.centered h v j w).error R.length
  rw [Loop.upper_single] at hf
  have hh : |(offset (S.a i) A:ℝ)-log (tax ((S.a i).Register A) (S.a i).weight)| ≤
      (S.a i).mesh^2/4 := (Numeric.tax_error _ _ _).trans (((S.a i).offset (S.ha i)).trans
      ((show (S.a i).margin ≤ (S.a i).error from exp_le_exp.mpr
        (by linarith [(S.a i).prec_min])).trans (S.a i).query_mesh))
  unfold exactScore
  rw [← fields_update,no,weight_eq _ _ (fields_h (Function.update v j w))]
  change |(_ : ℝ) - _ - (log (Process.total (S.a i).weight
    (R.grouped.line.energy true (fields_h (Function.update v j w))) (Flags.marked j)) - _)| ≤
      (S.a i).mesh^2/2
  rw [abs_le] at hh hf ⊢
  constructor <;> linarith [(S.a i).query_mesh]

theorem queries (h : S.Reader W) (v : S.State i m) (j : Fin m) :
    (S.config i).queries R.grouped.line (S.a i).weight (S.fields v) j (R.score W v j) := by
  intro w _
  change |R.exactScore v j w - (S.config i).mesh^2 * R.score W v j w| ≤ _
  have hp := (S.settings i).pos
  unfold score
  split
  · rename_i hw
    let u : S.Choice i := ⟨w,hw⟩
    let a := (R.answer W v j u).log (S.a i).size
    have he : (S.config i).mesh = (↑((2^(S.a i).base:ℚ)⁻¹):ℝ) := by
      change (S.a i).mesh = _
      rw [Plan.mesh,Rates.tiny];push_cast;rfl
    rw [integer,Numeric.query_eq _ he]
    apply (abs_sub_le _ ((a:ℝ)-offset (S.a i) A) _).trans
    rw [abs_sub_comm _ ((a:ℝ)-_)]
    exact (add_le_add (R.accurate h v j u) ((S.config i).nearest hp _)).trans_eq (by ring)
  exact ((S.config i).nearest hp _).trans (by linarith [sq_nonneg (S.config i).mesh])

end Interval
end Board


end JointAreaLaws.Walk
