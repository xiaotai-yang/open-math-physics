import JointAreaLaws.Skeleton
import JointAreaLaws.Schmidt

/-!
Schatten tests and finite sections. For 1 < p < ∞ we use q given by
1/p + 1/q = 1. In the thermal interpolation only 2 ≤ p < ∞ is needed.
-/
noncomputable section
namespace JointAreaLaws

open Matrix Finset Gibbs CkgGap
open scoped Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {p q : ℝ}

abbrev Test (q : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  {L : Op ι // schattenNorm q L ≤ 1}

theorem test_bound (A : Op ι) (hp : 1 < p) (hpq : 1/p + 1/q = 1)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ L : Test q ι, ‖trace (L.val * A)‖ ≤ a) :
    schattenNorm p A ≤ a := by
  by_cases he : A = 0
  · rw [(schattenNorm_eq_zero_iff (by linarith : 0 < p) A).mpr he]
    exact ha
  obtain ⟨L,hl,heq⟩ := exists_schattenNorm_dual_witness hp hpq he
  have k : ‖trace (L * A)‖ ≤ a := h ⟨L,hl.le⟩
  rwa [heq,Complex.norm_real,Real.norm_of_nonneg (schattenNorm_nonneg _ _)] at k

def sample (q : ℝ) (X : Op (ι × κ)) (L : Test q ι) (R : Test q κ) :=
  trace (matKron L.val R.val * X)

def sliceLeft (X : Op (ι × κ)) (R : Op κ) :=
  matPtrace2 (matKron (1 : Op ι) R * X)

def sliceRight (X : Op (ι × κ)) (L : Op ι) :=
  matPtrace1 (matKron L (1 : Op κ) * X)

theorem sliceLeft_trace (X : Op (ι × κ)) (L : Op ι) (R : Op κ) :
    trace (L * sliceLeft X R) = trace (matKron L R * X) := by
  rw [sliceLeft,trace_mul_comm,← trace_mul_matKron_left,trace_mul_comm,← Matrix.mul_assoc,
    matKron_mul,mul_one,one_mul]

theorem sliceRight_trace (X : Op (ι × κ)) (L : Op ι) (R : Op κ) :
    trace (R * sliceRight X L) = trace (matKron L R * X) := by
  rw [sliceRight,trace_mul_comm,← trace_mul_matKron_right,trace_mul_comm,← Matrix.mul_assoc,
    matKron_mul,mul_one,one_mul]

theorem test_separates (hp : 1 < p) (hpq : 1/p + 1/q = 1)
    {A B : Op ι} (h : ∀ L : Test q ι, trace (L.val * A) = trace (L.val * B)) :
    A = B := by
  apply sub_eq_zero.mp
  apply (schattenNorm_eq_zero_iff (by linarith : 0 < p) _).mp
  apply le_antisymm _ (schattenNorm_nonneg _ _)
  refine test_bound _ hp hpq le_rfl fun L => ?_
  rw [Matrix.mul_sub,trace_sub,h,sub_self,norm_zero]

theorem sample_ext (hp : 1 < p) (hpq : 1/p + 1/q = 1)
    {X Y : Op (ι × κ)} (h : ∀ L R, sample q X L R = sample q Y L R) : X = Y := by
  have e (R : Test q κ) : sliceLeft X R.val = sliceLeft Y R.val := by
    refine test_separates hp hpq fun L => ?_
    rw [sliceLeft_trace,sliceLeft_trace]
    exact h L R
  have e' (L : Op ι) : sliceRight X L = sliceRight Y L := by
    refine test_separates hp hpq fun R => ?_
    rw [sliceRight_trace,sliceRight_trace,← sliceLeft_trace,e,sliceLeft_trace]
  ext ⟨a,b⟩ ⟨c,d⟩
  have k := congrArg (fun M => trace (Matrix.single d b 1 * M)) (e' (Matrix.single c a 1))
  dsimp only at k
  rw [sliceRight_trace,sliceRight_trace] at k
  change trace ((Matrix.single c a 1 ⊗ₖ Matrix.single d b 1) * X) =
    trace ((Matrix.single c a 1 ⊗ₖ Matrix.single d b 1) * Y) at k
  simpa only [single_kronecker_single,one_mul,trace_single_mul,one_smul] using k

variable {α : Type} [Fintype α]

theorem sample_sum (L : α → Op ι) (R : α → Op κ) (x : Test q ι) (y : Test q κ) :
    sample q (∑ i, L i ⊗ₖ R i) x y =
      ∑ i, trace (x.val * L i) * trace (y.val * R i) := by
  change trace ((x.val ⊗ₖ y.val) * _) = _
  simp only [Matrix.mul_sum,trace_sum,← mul_kronecker_mul,trace_kronecker]

def Short (X : Op (ι × κ)) (r : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (L : α → Op ι) (R : α → Op κ),
    Fintype.card α ≤ r ∧ X = ∑ i, L i ⊗ₖ R i

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Short.sub {X Y : Op (ι × κ)} {r s : ℕ}
    (hx : Short X r) (hy : Short Y s) : Short (X - Y) (r+s) := by
  obtain ⟨α,ia,L,R,hl,rfl⟩ := hx
  obtain ⟨β,ib,M,N,hm,rfl⟩ := hy
  refine ⟨α ⊕ β,inferInstance,Sum.elim L (fun j => -M j),Sum.elim R N,?_,?_⟩
  · rw [Fintype.card_sum]; omega
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sub_eq_add_neg]
    rw [← Finset.sum_neg_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ext; simp [kroneckerMap_apply]

theorem Short.pivot {X : Op (ι × κ)} {n : ℕ} (hx : Short X n)
    (P : Pivot (sample q X)) (hm : 0 < P.mass) : P.size ≤ n := by
  obtain ⟨α,ia,L,R,hl,rfl⟩ := hx
  exact (P.rank_bound (fun i x => trace (x.val * L i)) (fun i y => trace (y.val * R i))
    (sample_sum L R) hm).trans hl

namespace Pivot
variable {X : Op (ι × κ)} (P : Pivot (sample q X))

def lFactor (i : P.I) := sliceLeft X (P.col i).val

def rFactor (i : P.I) := ∑ j, P.mat⁻¹ i j • sliceRight X (P.row j).val

def tensor := ∑ i, P.lFactor i ⊗ₖ P.rFactor i

theorem short : Short P.tensor P.size := ⟨P.I,P.fin,P.lFactor,P.rFactor,le_rfl,rfl⟩

theorem rFactor_trace (i : P.I) (y : Test q κ) :
    trace (y.val * P.rFactor i) = P.weight y i := by
  simp only [rFactor,Matrix.mul_sum,trace_sum,Matrix.mul_smul,trace_smul,smul_eq_mul,
    sliceRight_trace]
  rfl

theorem sample_tensor (x : Test q ι) (y : Test q κ) :
    sample q P.tensor x y = P.approx x y := by
  rw [tensor,sample_sum]
  simp only [lFactor,sliceLeft_trace,rFactor_trace]
  rfl

end Pivot

def Cheap (p : ℝ) (X : Op (ι × κ)) (b : ℝ) : Prop := ∃ c ∈ costs p X, c ≤ b

theorem Cheap.add {X Y : Op (ι × κ)} {a b : ℝ}
    (hx : Cheap p X a) (hy : Cheap p Y b) : Cheap p (X+Y) (a+b) := by
  obtain ⟨_,⟨α,ia,L,R,rfl,rfl⟩,hl⟩ := hx
  obtain ⟨_,⟨β,ib,M,N,rfl,rfl⟩,hm⟩ := hy
  refine ⟨_,⟨α ⊕ β,inferInstance,Sum.elim L M,Sum.elim R N,?_,rfl⟩,?_⟩
  · simp [Fintype.sum_sum_type]
  · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using add_le_add hl hm

theorem Cheap.mono {X : Op (ι × κ)} {a b : ℝ}
    (hx : Cheap p X a) (h : a ≤ b) : Cheap p X b := by
  obtain ⟨c,hc,he⟩ := hx
  exact ⟨c,hc,he.trans h⟩

theorem Cheap.bound {X : Op (ι × κ)} {a : ℝ} (hx : Cheap p X a) : projective p X ≤ a := by
  obtain ⟨c,hc,he⟩ := hx
  exact (csInf_le (costs_bddBelow _ _) hc).trans he

theorem cheap_of_short {X : Op (ι × κ)} {r : ℕ} {a : ℝ}
    (hp : 1 < p) (hpq : 1/p + 1/q = 1) (hx : Short X r)
    (ha : 0 ≤ a) (ht : ∀ L R, ‖sample q X L R‖ ≤ a) :
    Cheap p X (r * (a*2)) := by
  obtain ⟨P,hn,hf,hw⟩ := Pivot.stable _ r (hx.pivot (q := q)) ha ht
  have he : X = P.tensor := sample_ext hp hpq fun L R =>
    (hf L R).trans (P.sample_tensor L R).symm
  refine ⟨_,⟨P.I,P.fin,P.lFactor,P.rFactor,he,rfl⟩,?_⟩
  calc
    _ ≤ ∑ _ : P.I, a * 2 := by
      refine sum_le_sum fun i _ => mul_le_mul ?_ ?_ (schattenNorm_nonneg _ _) ha
      · refine test_bound _ hp hpq ha fun L => ?_
        rw [Pivot.lFactor,sliceLeft_trace]; exact ht L (P.col i)
      · refine test_bound _ hp hpq (by norm_num) fun R => ?_
        rw [Pivot.rFactor_trace]; exact hw R i
    _ = (P.size : ℝ) * (a*2) := by rw [sum_const,nsmul_eq_mul,card_univ]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

end JointAreaLaws
