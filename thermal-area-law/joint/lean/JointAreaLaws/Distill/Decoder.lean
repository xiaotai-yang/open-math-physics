import JointAreaLaws.Distill.Readout
import JointAreaLaws.Distill.Rate

/-! The classical probability space used to analyze a local decoder.
Only the U and V tags are sent. The ensemble and Bell indices are summed
out, and are never inputs to the recovery procedure. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

structure Decoder (A B U V I : Type) where
  fst : A ↪ U × Str I
  snd : B ↪ V × Str I
  keep : U × V → Finset I

abbrev Test (X U V I : Type) := X × (U × V) × Label I

variable {A B U V I X L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype I] [DecidableEq I] [Fintype X] [Fintype L] [DecidableEq L]

namespace Decoder
variable (W : Decoder A B U V I) (M : Mix A B X)

def law (z : Test X U V I) :=
  M.p z.1 * prob (branch W.fst W.snd (M.ket z.1) z.2.1) z.2.2
def score (z : Test X U V I) := yieldScore (W.keep z.2.1) z.2.2

omit [Fintype U] [Fintype V] in
theorem nn (z : Test X U V I) : 0 ≤ W.law M z := mul_nonneg (M.pos _) (prob_nn _ _)

theorem total : ∑ z,W.law M z = 1 := by
  simp only [Fintype.sum_prod_type,law,← mul_sum]
  -- Restore the Bell label before applying Parseval.
  have h (u : Wave I) : (∑ a,∑ b,prob u (a,b)) = mass u :=
    (Fintype.sum_prod_type _).symm.trans (prob_sum u)
  have e (v : Vec A B) : (∑ a,∑ b,mass (branch W.fst W.snd v (a,b))) = mass v :=
    (Fintype.sum_prod_type _).symm.trans (branch_mass _ _ _)
  simp only [h,e,M.norm,mul_one,M.total]

def mean := ∑ z,W.law M z * W.score z

def gain (v : Vec A B) :=
  ∑ t, ∑ e, prob (branch W.fst W.snd v t) e * yieldScore (W.keep t) e

theorem mean_eq : W.mean M = ∑ x,M.p x * W.gain (M.ket x) := by
  unfold mean
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [law,score,gain,mul_assoc,mul_sum]

def parallel (L : Type) [Fintype L] : Decoder (L → A) (L → B) (L → U) (L → V) (L × I) :=
  ⟨many L W.fst,many L W.snd,fun t => flags (fun i => W.keep (t.1 i,t.2 i))⟩

def sequence (L X U V I : Type) : (L → Test X U V I) ≃ Test (L → X) (L → U) (L → V) (L × I) :=
  (zip _ _ _).trans ((Equiv.refl _).prodCongr
    ((zip _ _ _).trans ((zip L U V).prodCongr (pack L I))))

omit [Fintype U] [Fintype V] in
theorem law_parallel (z : L → Test X U V I) :
    (W.parallel L).law (copies L M) (sequence L X U V I z) = iid (W.law M) z := by
  let x (l) := (z l).1
  let t (l) := (z l).2.1
  let e (l) := (z l).2.2
  change iid M.p x * prob (branch (many L W.fst) (many L W.snd)
    (bundle (M.ket ∘ x)) (zip _ _ _ t)) (pack _ _ e) = _
  rw [branch_many,prob_pack,iid,← prod_mul_distrib]
  rfl

omit [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Fintype X] [DecidableEq L] in
theorem score_parallel (z : L → Test X U V I) :
    (W.parallel L).score (sequence L X U V I z) = ∑ i,W.score (z i) :=
  score_pack (fun l => W.keep (z l).2.1) (fun l => (z l).2.2)

theorem mean_parallel :
    (W.parallel L).mean (copies L M) = Fintype.card L * W.mean M := by
  unfold mean
  rw [← (sequence L X U V I).sum_comp]
  simp only [law_parallel,score_parallel]
  exact iid_mean _ _ (W.total M)

end Decoder
end JointAreaLaws.Distill
