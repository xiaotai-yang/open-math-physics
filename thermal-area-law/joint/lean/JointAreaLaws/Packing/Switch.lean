import JointAreaLaws.Packing.Padding
import JointAreaLaws.Output.Expansion

/-! A single operator digit is either the identity or a matrix unit tensored with an auxiliary identity. Out-of-range requests give the zero operator. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower
variable {d R k m p : ℕ} {A B I : Type} [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B]

theorem kron_small {P : Op A} {Q : Op B} (h : ‖P‖ ≤ 1) (g : ‖Q‖ ≤ 1) : ‖P ⊗ₖ Q‖ ≤ 1 :=
  (op_kron_le P Q).trans ((mul_le_mul h g (norm_nonneg _) zero_le_one).trans (one_mul _).le)

theorem tensor_small [Nonempty A] {f : I → Op A} (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖tensor f‖ ≤ 1 := by
  simpa only [prod_const_one] using Emit.tensor_norm (fun _ => 1) (fun _ => zero_lt_one) hf

open scoped Classical in
def truth (P : Prop) : ℂ := if P then 1 else 0

@[simp] theorem truth_true : truth True = 1 := if_pos trivial
@[simp] theorem truth_false : truth False = 0 := if_neg id

theorem truth_mul (P Q : Prop) : truth P * truth Q = truth (P ∧ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]

omit [DecidableEq I] in
theorem truth_prod (P : I → Prop) : (∏ i, truth (P i)) = truth (∀ i,P i) := by
  classical
  simp only [truth,Fintype.prod_ite_zero,prod_const_one]
  split <;> simp_all

def passes (q a b : ℕ) (x y : Glyph d) : Prop :=
  x.val / q = y.val / q ∧ a = x.val % q ∧ b = y.val % q

def gate (d q a b : ℕ) : Op (Glyph d) := Matrix.of fun x y => truth (passes q a b x y)

theorem gate_star (d q a b : ℕ) : (gate d q a b)ᴴ = gate d q b a := by
  ext x y
  have he : passes q a b y x ↔ passes q b a x y := by unfold passes;grind
  by_cases ht : passes q a b y x <;> simp [gate,← he,ht]

theorem gate_small {q : ℕ} (h : q ∣ d.factorial) (hq : 0 < q) (a b : ℕ) :
    ‖gate d q a b‖ ≤ 1 := by
  by_cases hab : a < q ∧ b < q
  · let e := splitDigit h
    let M : Op (Fin q) := Matrix.single ⟨a,hab.1⟩ ⟨b,hab.2⟩ 1
    have he : gate d q a b = ((1 : Op (Fin (d.factorial/q))) ⊗ₖ M).submatrix e e := by
      ext x y
      unfold M
      rw [gate,Matrix.of_apply,submatrix_apply,kroneckerMap_apply,single_apply,Matrix.one_apply]
      simp only [Fin.ext_iff]
      change truth (passes q a b x y) = (if x.val/q=y.val/q then (1:ℂ) else 0) *
        (if a=x.val%q ∧ b=y.val%q then 1 else 0)
      unfold passes
      split_ifs <;> simp_all only [and_self,truth_true,truth_false,mul_one,
        mul_zero,false_and,and_false]
    haveI : Nonempty (Fin (d.factorial/q)) :=
      ⟨⟨0,Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos d) h) hq⟩⟩
    change opNorm _ ≤ 1
    rw [he,← sx_zero,sx_relabel,sx_zero]
    apply kron_small opNorm_one.le
    exact (sx_zero M).symm.le.trans (sx_single _ le_rfl _ _).le
  have he : gate d q a b = 0 := by
    ext x y
    have hh : ¬ passes q a b x y := fun ht =>
      hab ⟨ht.2.1.symm ▸ Nat.mod_lt x.val hq,ht.2.2.symm ▸ Nat.mod_lt y.val hq⟩
    simp [gate,hh]
  rw [he,norm_zero];exact zero_le_one

def marked (n : ℕ) (l : List ℕ) (z : Slot R k m) :=
  used n z.1 z.2 ∧ source n z.1 z.2 ∈ l

instance (n : ℕ) (l : List ℕ) (z : Slot R k m) : Decidable (marked n l z) := by
  unfold marked;infer_instance

variable (Λ : Box 1 d) (l : List ℕ) (u : Pairing d p)

def switch (z : Slot R k m) : Op (Glyph d) :=
  let i := prior l (source Λ.length z.1 z.2)
  if marked Λ.length l z then gate d (sizeAt Λ z) (axis d u.1 i) (axis d u.2 i) else 1

theorem switch_small (z : Slot R k m) : ‖switch Λ l u z‖ ≤ 1 := by
  unfold switch;dsimp only;split
  · exact gate_small (divides _ _) (size_pos _ _) _ _
  exact opNorm_one.le

theorem switch_star (z : Slot R k m) : (switch Λ l u z)ᴴ = switch Λ l u.swap z := by
  unfold switch;dsimp only;split
  · exact gate_star _ _ _ _
  exact conjTranspose_one


end JointAreaLaws.Packing
