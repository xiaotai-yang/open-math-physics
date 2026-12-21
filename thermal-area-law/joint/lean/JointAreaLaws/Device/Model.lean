import JointAreaLaws.Device.TrialCost
import JointAreaLaws.Wire.Order

/-! The virtual device. Each contact acts on one lead input under the
control of the flag at its leaf. The field on the lead without that
control is kept as a separate term. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Real Finset Tree Clock Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {R Y X : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X] {m n : ℕ} {q : ℝ}

omit [DecidableEq Y] in
theorem block_form (P : X → Op Y) (v : X × Y → ℂ) :
    form (Decode.block P) v = ∑ x,form (P x) (fun y => v (x,y)) := by
  rw [form_pair,Fintype.sum_prod_type]
  simp only [form_pair,mulVec,dotProduct,Fintype.sum_prod_type,Decode.block_entry,
    ite_mul,zero_mul,← ite_sum_zero,sum_ite_eq,mem_univ,if_true]

structure Fields (R Y : Type) [Fintype Y] [DecidableEq Y] (m : ℕ) where
  base : Op Y
  field : Address R m → Op Y
  herm : base.IsHermitian
  adj : ∀ i,(field i).IsHermitian
  bound : ∀ i, ‖field i‖ ≤ 1

namespace Fields
variable (L : Fields R Y m)

def test (a : Address R m) := testOf (L.field a) (L.adj a) (L.bound a)

def aim (u : Input R m) := L.base + ∑ a,if u a then L.field a else 0

def gateTerm (a : Address R m) (x : Book R m n) :=
  if flag (x (leafAt n a)) then L.field a else 0

def fieldAt (x : Book R m n) := ((amount n/2^m:ℝ):ℂ) • ∑ i,L.gateTerm i x

def localEnergy (h : ℝ) (x : Book R m n) :=
  L.base + L.fieldAt x + (soft (24*h) x : ℂ) • (1 : Op Y)

def matrix (hq : |q| ≤ 1) (n : ℕ) (h T : ℝ) :=
  (T:ℂ) • ((combo hq R m n) ⊗ₖ (1:Op Y)) +
    Decode.block (fun z : Raw R m n => L.localEnergy h z.2.1)

def onBook (Y : Type) (R : Type) [Fintype R] [DecidableEq R] (m n : ℕ) :=
  Equiv.prodCongr (encode R m n) (Equiv.refl Y)

omit [DecidableEq R] in
theorem aim_form (x : Input R m) (v : Waves Y) :
    form (L.aim x) v = form L.base v + idealValue L.test x v := by
  rw [aim,form_add,form_sum]
  congr 1
  exact sum_congr rfl fun i _ => by split; rfl;exact form_zero _

omit [DecidableEq R] in
theorem field_form (x : Book R m n) (v : Waves Y) :
    form (L.fieldAt x) v = contact L.test x v := by
  rw [fieldAt,form_scale,form_sum,contact]
  congr 1
  exact sum_congr rfl fun i _ => by unfold gateTerm;split; rfl;exact form_zero _

omit [DecidableEq R] in
theorem local_form (h : ℝ) (x : Book R m n) (v : Waves Y) :
    form (L.localEnergy h x) v =
      form L.base v + contact L.test x v + soft (24*h) x*‖v‖^2 := by
  rw [localEnergy,form_add,form_add,field_form,form_scale,form_one,EuclideanSpace.norm_sq_eq];rfl

omit [DecidableEq R] in
theorem local_h (h : ℝ) (x : Book R m n) : (L.localEnergy h x).IsHermitian := by
  have hb (a) : (L.gateTerm a x).IsHermitian := by
    unfold gateTerm;split;exact L.adj _;exact isHermitian_zero
  have hf : (∑ i,L.gateTerm i x).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum];exact sum_congr rfl fun i _ => (hb i).eq
  exact (L.herm.add (hf.smul (by simp [IsSelfAdjoint]))).add
    (isHermitian_one.smul (by simp [IsSelfAdjoint]))

theorem selfadjoint (hq : |q| ≤ 1) (n : ℕ) (h T : ℝ) :
    (L.matrix hq n h T).IsHermitian := by
  have hc : (combo hq R m n).IsHermitian := by
    simp only [combo,hard,IsHermitian,conjTranspose_sum,conjTranspose_smul,hard_star,
      Complex.star_def,Complex.conj_ofReal]
  exact ((embed_hermitian (leftOp _ _) hc).smul (by simp [IsSelfAdjoint])).add
    (Decode.block_hermitian fun _ => L.local_h _ _)

variable (v : Raw R m n × Y → ℂ)

def baseline := ∑ z, form L.base (fun y => v (z,y))

theorem requested (f : Book R m n → Input R m) :
    form (Decode.block (fun z : Raw R m n => L.aim (f z.2.1))) v =
      L.baseline v + message L.test v f := by
  rw [block_form,baseline,message,← sum_add_distrib]
  exact sum_congr rfl fun z _ => L.aim_form _ (wave v z)

theorem value (hq : |q| ≤ 1) (h T : ℝ) :
    form ((L.matrix hq n h T).submatrix (onBook Y R m n) (onBook Y R m n)) v =
    T*energy hq v + (L.baseline v + output L.test v + average v (fun z => soft (24*h) (coded z))) := by
  rw [Decode.renamed_form,matrix,form_add,form_scale,Decode.first_form,block_form]
  congr 1
  · congr 1
    exact sum_congr rfl fun i _ => combo_eq hq (across v i)
  rw [← Equiv.sum_comp (encode R m n),baseline,output,average,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have he (y) : (onBook Y R m n).symm ((encode R m n) z,y) = (z,y) :=
    Prod.ext ((encode R m n).symm_apply_apply _) rfl
  simp only [Function.comp_apply,he]
  exact L.local_form h (coded z) (wave v z)

theorem request_trial (u : Input R m × Y → ℂ) (q : ℝ) (hn : 2^m ≤ n+1) :
    L.baseline (trial q n u) + message L.test (trial q n u) (content (alphabet m)) =
      form (Decode.block L.aim) u := by
  rw [← L.requested,block_form,block_form]
  let F (a : Input R m) := form (L.aim a) (fun y => u (a,y))
  have he (z : Raw R m n) :
      form (L.aim (content (alphabet m) z.2.1)) (fun i => trial q n u (z,i)) =
        coeff q z ^ 2 * F (assign z) := by
    rw [show (fun i => trial q n u (z,i)) = (coeff q z:ℂ) • (fun i => u (assign z,i)) from
      funext (trial_entry q n u z),Wire.form_scalar,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  simp_rw [he]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  exact weighted_sum q hn (fun a => (F a:ℂ))

end Fields
end JointAreaLaws.Device
