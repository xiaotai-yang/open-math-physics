import JointAreaLaws.Distill.BellUnit

/-! Conjugating all left Kraus maps commutes with taking the left
partial transpose of an input matrix. Signed ensembles are allowed. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs Matrix
variable {A B C D I J X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

/-- Partial transpose on the first party, in the fixed product basis. -/
def pt (M : Op (A × B)) : Op (A × B) :=
  Matrix.of fun z w => M (w.1,z.2) (z.1,w.2)

omit [Fintype A] [Fintype B] in
theorem pt_hermitian {M : Op (A × B)} (h : M.IsHermitian) : (pt M).IsHermitian := by
  ext x y; exact h.apply (y.1,x.2) (x.1,y.2)

namespace Instrument

def conjugated (P : Instrument A C I) : Instrument A C I where
  op i := linear (fun x => star (P.op i (star x))) (by
    intro x y c; simp only [star_add,star_smul,map_add,map_smul,star_star])
  total v := by
    have h {E : Type} [Fintype E] (x : E → ℂ) : mass (star x)=mass x := by
      simp [mass]
    change (∑ i,mass (star (P.op i (star v)))) = _
    simp only [h,P.total]

def jointMap (P : Instrument A C I) (Q : Instrument B D J) (w : I × J) :=
  linear (P.both Q w) (P.both_add Q w)

variable [DecidableEq A] [DecidableEq B] (P : Instrument A C I) (Q : Instrument B D J)
  (w : I × J)

theorem entry (p : A × B) (s : C × D) :
    jointMap P Q w (Pi.single p 1) s =
      P.op w.1 (Pi.single p.1 1) s.1 * Q.op w.2 (Pi.single p.2 1) s.2 := by
  have he : (Pi.single p 1 : Vec A B) = simple (Pi.single p.1 1) (Pi.single p.2 1) := by
    funext z
    by_cases hz : z.1=p.1 <;> simp [simple,Pi.single_apply,Prod.ext_iff,hz]
  rw [he]
  exact congrFun (simple_map P Q _ _ w) s

theorem conj_single (i : I) (a : A) :
    P.conjugated.op i (Pi.single a 1) = star (P.op i (Pi.single a 1)) := by
  have h : star (Pi.single a 1 : A → ℂ) = Pi.single a 1 := by
    funext j; simp [Pi.single_apply,apply_ite]
  exact congrArg (fun v => star (P.op i v)) h

omit [DecidableEq A] [DecidableEq B] in
theorem transpose_action (p : X → ℝ) (u : X → Vec A B) (q : Y → ℝ) (v : Y → Vec A B)
    (h : ∀ a b a' b',moment q v (a,b) (a',b') = moment p u (a',b) (a,b'))
    (c : C) (d : D) (c' : C) (d' : D) :
    moment q (fun y => P.conjugated.both Q w (v y)) (c,d) (c',d') =
      moment p (fun x => P.both Q w (u x)) (c',d) (c,d') := by
  classical
  change moment q (fun y => jointMap P.conjugated Q w (v y)) _ _ =
    moment p (fun x => jointMap P Q w (u x)) _ _
  rw [moment_linear,moment_linear]
  simp only [Fintype.sum_prod_type,entry,conj_single,Pi.star_apply,star_mul',star_star,h]
  conv_lhs =>
    arg 2;ext a
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

end Instrument
end JointAreaLaws.Distill
