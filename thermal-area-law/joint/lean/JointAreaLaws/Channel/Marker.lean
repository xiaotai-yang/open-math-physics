import JointAreaLaws.Kernel.Size

/-! Encoding a history of two boundary windows and one physical output. The output matrix is inserted at the very first time. -/
noncomputable section
namespace JointAreaLaws.Channel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel Process
variable {X Y A B : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Nonempty X] [Nonempty Y] {n : ℕ}

def point (C : Op X) (t : Fin n) := if t.val = 0 then C else 1
def marker (W : Fin n → Op Y) (C : Op X) :=
  tensor (fun t => matKron (point C t) (W t))

omit [Nonempty X] in
theorem point_prod (C : Op X) (hn : 0 < n) :
    (List.ofFn (point C : Fin n → Op X)).prod = C := by
  cases n with
  | zero => omega
  | succ n => simp [List.ofFn_succ,point]

omit [Nonempty Y] in
theorem marker_bound (W : Fin n → Op Y) (C : Op X) (hn : 0 < n) (hw : ∀ t, ‖W t‖ ≤ 1) :
    Bound history (marker W C) ‖C‖ := by
  have he := history_bound (A := fun t => matKron (point C t) (W t))
    (a := fun t => if t.val = 0 then ‖C‖ else 1) (by
      intro t
      apply (op_kron_le _ _).trans
      apply (mul_le_of_le_one_right (opNorm_nonneg _) (hw t)).trans
      unfold point
      by_cases hi : t.val = 0 <;> simp [hi,opNorm])
  have hu : ∏ t : Fin n, (if t.val = 0 then ‖C‖ else 1) = ‖C‖ := by
    rw [prod_eq_single (⟨0,hn⟩:Fin n)]
    · simp
    · intro j _ hj;exact if_neg (fun h => hj (Fin.ext h))
    simp
  rw [hu] at he;exact he

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y] in
theorem marker_sum (W : Fin n → Op Y) (P Q : Op X) (hn : 0 < n) :
    marker W (P-Q) = marker W P - marker W Q := by
  let i : Fin n := ⟨0,hn⟩
  let A := fun t => matKron (1:Op X) (W t)
  have he (C : Op X) : marker W C = tensor (Function.update A i (matKron C (W i))) := by
    unfold marker;congr 1;funext t
    by_cases ht : t = i
    · subst t;rw [Function.update_self];rfl
    rw [Function.update_of_ne ht,point,if_neg (fun h => ht (Fin.ext h))]
  rw [he,he,he,tensor_change]
  congr 2;ext;simp [matKron,sub_mul]

variable [Fintype A] [Fintype B]

def mix (W : A → B → Fin n → Op Y) (l : A → ℝ) (r : B → ℝ) (M : Table A B X) :=
  ∑ a,∑ b,((l a:ℂ)*r b) • marker (W a b) (M a b)

omit [Fintype X] [Fintype Y] [DecidableEq Y] [Nonempty X] [Nonempty Y] in
theorem mix_sub (W : A → B → Fin n → Op Y) (l : A → ℝ) (r : B → ℝ) (M N : Table A B X)
    (hn : 0 < n) : mix W l r (M-N) = mix W l r M - mix W l r N := by
  simp only [mix,Pi.sub_apply,marker_sum _ _ _ hn,smul_sub,sum_sub_distrib]

omit [Nonempty Y] in
theorem mix_bound (W : A → B → Fin n → Op Y) (M : Table A B X) (hn : 0 < n)
    (hw : ∀ a b t,‖W a b t‖ ≤ 1) {l : A → ℝ} {r : B → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : ∑ a,l a^2 ≤ p^2) (hr : ∑ b,r b^2 ≤ q^2) :
    Bound history (mix W l r M) (p*q*size M) := by
  have hh := Bound.sum univ _ _ fun a _ => Bound.sum univ _ _ fun b _ =>
    (marker_bound (W a b) (M a b) hn (hw a b)).smul ((l a:ℂ)*r b)
  apply hh.mono
  have hu := sum_mul_sq_le_sq_mul_sq univ (fun z : A × B => ‖(l z.1:ℂ)*r z.2‖)
    (fun z => ‖M z.1 z.2‖)
  simp only [Fintype.sum_prod_type] at hu
  apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (size_nn _))
  rw [mul_pow,size_sq,mul_pow]
  apply hu.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul hl hr (by positivity) (by positivity)


end JointAreaLaws.Channel
