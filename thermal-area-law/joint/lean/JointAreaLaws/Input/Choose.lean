import JointAreaLaws.Input.Precision

/-! Searching for the smallest admissible integer width using only rational comparisons. The search runs on a binary counter. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {fast : Bool} {p u : ℕ} {B T : ℚ}

def Ready (fast : Bool) (p : ℕ) (b t : ℝ) (u : ℕ) : Prop :=
  ((100 ≤ u ∧ p ≤ u^2) ∧ b ≤ (u:ℝ)^2) ∧
    (if fast then b*p ≤ (u:ℝ)^3
      else (p ≤ u ∧ 2*t^2 ≤ (1+b)*(u:ℝ)^2))

def test (fast : Bool) (p : ℕ) (b t : ℚ) (u : ℕ) : Bool :=
  ((decide (100 ≤ u) && decide (p ≤ u^2)) && decide (b ≤ (u:ℚ)^2)) &&
    (if fast then decide (b*p ≤ (u:ℚ)^3)
      else decide (p ≤ u) && decide (2*t^2 ≤ (1+b)*(u:ℚ)^2))

theorem test_spec : test fast p B T u = true ↔ Ready fast p B T u := by
  cases fast <;> simp only [test,Ready,Bool.and_eq_true,decide_eq_true_eq,
    if_true,Bool.false_eq_true,if_false] <;> norm_cast

open scoped Classical in
def choose (fast : Bool) (p : ℕ) (B T : ℚ) :=
  if h : ∃ u,test fast p B T u = true then Nat.find h else 0

theorem choose_spec (h : Ready fast p B T u) :
    Ready fast p B T (choose fast p B T) ∧ choose fast p B T ≤ u := by
  have he : ∃ v,test fast p B T v = true := ⟨u,test_spec.mpr h⟩
  rw [choose,dif_pos he]
  exact ⟨test_spec.mp (Nat.find_spec he),Nat.find_min' he (test_spec.mpr h)⟩

theorem choose_min (h : Ready fast p B T (choose fast p B T))
    (hu : u ≤ choose fast p B T) :
    (!test fast p B T u) = token u (choose fast p B T) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',token,decide_eq_true_eq]
  constructor
  · intro he
    exact lt_of_le_of_ne hu (by rintro rfl;rw [test_spec.mpr h] at he;contradiction)
  intro hl
  by_contra! ht
  have hh := (choose_spec (test_spec.mp (Bool.eq_true_of_not_eq_false ht))).2
  exact hl.not_ge hh

variable {I : Type} {C : Context I} {m n : I → ℕ} {x y : I → ℚ} {z : I → ℤ}

theorem calc_readReal (hm : Calc C m) (hs : Small C.r m) (hz : Calc C z) :
    Calc C fun i => readReal (m i) (z i) :=
  hz.ofInt.qdiv ((Calc.const _ 2).qpow hm hs)
theorem calc_raised (hm : Calc C m) (hs : Small C.r m) (hz : Calc C z) :
    Calc C fun i => raised (m i) (z i) := calc_readReal hm hs (hz.iadd (Calc.const _ 1))

theorem calc_test (fast : Bool) (hm : Calc C m) (hx : Calc C x) (hy : Calc C y) (hn : Calc C n) :
    Calc C fun i => test fast (m i) (x i) (y i) (n i) := by
  have hs := hn.toRat.qpow (Calc.const _ 2) (Small.const _ _)
  apply ((((Calc.const _ 100).le hn).and (hm.le (hn.pow_const 2))).and (hx.qle hs)).and
  cases fast
  · exact (hm.le hn).and (((Calc.const _ 2).qmul
      (hy.qpow (Calc.const _ 2) (Small.const _ _))).qle (((Calc.const _ 1).qadd hx).qmul hs))
  exact (hx.qmul hm.toRat).qle (hn.toRat.qpow (Calc.const _ 3) (Small.const _ _))

theorem calc_choose (fast : Bool) (hm : Calc C m) (hx : Calc C x) (hy : Calc C y)
    (hs : Small C.r fun i => choose fast (m i) (x i) (y i))
    (h : ∀ i, Ready fast (m i) (x i) (y i) (choose fast (m i) (x i) (y i))) :
    Calc C fun i => choose fast (m i) (x i) (y i) := by
  apply Calc.while hs (fun _ k => k) (Calc.const _ 0) (count_bounded hs)
  · intro J D f k he hk hu
    exact (calc_test fast (he.lift hm) (he.lift hx) (he.lift hy) hu).not.congr
      fun j => choose_min (h _) (hk j)
  intro J D f k he hk hu;exact hu.succ


end JointAreaLaws.Input
