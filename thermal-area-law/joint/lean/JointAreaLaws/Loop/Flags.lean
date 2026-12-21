import JointAreaLaws.Loop.Network
import JointAreaLaws.Flags.Sweep

/-! Summing all flag patterns, or conditioning on a prescribed subset, by a single squared transfer matrix at each group. -/
noncomputable section
namespace JointAreaLaws.Loop
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {n d : ℕ} [NeZero d]

def bits (I : Type) [Fintype I] [DecidableEq I] : Finset I ≃ (I → Bool) where
  toFun s i := decide (i ∈ s)
  invFun u := univ.filter fun i => u i
  left_inv s := by ext;simp
  right_inv u := by funext i;simp

def upper (s : Finset I) := univ.filter (fun F : Finset I => s ⊆ F)

theorem upper_empty : upper (∅ : Finset I) = univ := by simp [upper]

theorem upper_single (i : I) : upper {i} = Flags.marked i := by simp [upper,Flags.marked]

def strength (w : ℝ) (s : Finset I) (i : I) (u : Bool) : ℝ :=
  if u then w^2 else if i ∈ s then 0 else 1

theorem strength_prod (w : ℝ) (s F : Finset I) :
    ∏ i,strength w s i (bits I F i) = if s ⊆ F then (w^F.card)^2 else 0 := by
  by_cases h : s ⊆ F
  · have he (i : I) : strength w s i (bits I F i) = if i ∈ F then w^2 else 1 := by
      by_cases hi : i ∈ F
      · simp [strength,bits,hi]
      simp [strength,bits,hi,mt (@h i) hi]
    simp only [if_pos h,he,← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
    rw [← pow_mul,Nat.mul_comm,pow_mul]
  rw [if_neg h]
  obtain ⟨i,hi,hf⟩ := not_subset.mp h
  exact prod_eq_zero (mem_univ i) (by simp [strength,bits,hi,hf])

abbrev FlagTile (J X : Type) := Bool → Bool → Tile J X

def square (w : ℝ) (s : Finset I) (i : I) (T : FlagTile J X) : Op (Bool × J × J) :=
  Matrix.of fun a b => (strength w s i a.1:ℂ) * pair (T a.1 b.1) (T a.1 b.1) a.2 b.2

def chosen (p : Perm I) (T : I → FlagTile J X) (F : Finset I) (i : I) :=
  T i (bits I F i) (bits I F (p i))

omit [DecidableEq J] [DecidableEq X] in
theorem flag_sum (w : ℝ) (s : Finset I) (p : Perm I) (T : I → FlagTile J X) :
    (value p (fun i => square w s i (T i))).re =
      ∑ F ∈ upper s,(w^F.card)^2 * matHsNorm (evaluate p (chosen p T F))^2 := by
  let U (i : I) (f g : Bool) := (strength w s i f:ℂ) • pair (T i f g) (T i f g)
  have he := products p U
  change value p (fun i => square w s i (T i)) = _ at he
  rw [he,← (bits I).sum_comp,Complex.re_sum,upper,sum_filter]
  refine sum_congr rfl fun F _ => ?_
  change (value p (fun i => (strength w s i (bits I F i):ℂ) •
    pair (chosen p T F i) (chosen p T F i))).re = _
  rw [constants,← Complex.ofReal_prod,strength_prod]
  split
  · rw [Complex.re_ofReal_mul,evaluate_hs]
  simp

def select (D : Data d J X Y Z) (j : J) (b : Bool) :=
  if b then Data.absent d j else D

def localTable (n : ℕ) (B : Op (Z × Y)) (P Q : Data d J X Y Z) : Tile J (X × Z × Y) :=
  site P.center (Data.joinGate n B P Q)

def tables (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z) (j : J)
    (i : I) : FlagTile J (X × Z × Y) :=
  fun a b => localTable n (B i) (select (P i) j a) (select (P (p i)) j b)

theorem flag_table (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z) (j : J)
    (F : Finset I) : Data.flagOp n p B P j F =
      renameOp (order p X Y Z) (evaluate p (chosen p (tables n p B P j) F)) := by
  rw [Data.flagOp,Data.chainOp,Loop.assemble_eq]
  apply congrArg (renameOp _)
  apply congrArg (evaluate _)
  funext i
  simp only [chosen,tables,select,bits,Equiv.coe_fn_mk,decide_eq_true_eq,localTable,piecewise]

theorem score_transfer (n : ℕ) (p : Perm I) (B : I → Op (Z × Y)) (P : I → Data d J X Y Z)
    (j : J) (s : Finset I) (w : ℝ) :
    score n p B P j w (upper s) = (value p (fun i => square w s i (tables n p B P j i))).re := by
  rw [flag_sum,Channel.score,Process.estimate]
  exact sum_congr rfl fun _ _ => by rw [flag_table,hs_rename]

theorem score_product {m : ℕ} (hm : 0 < m) (n : ℕ) (B : Fin m → Op (Z × Y))
    (P : Fin m → Data d J X Y Z) (j : J) (s : Finset (Fin m)) (w : ℝ) :
    score n (finRotate m) B P j w (upper s) =
      (trace (List.ofFn (fun i => square w s i (tables n (finRotate m) B P j i))).prod).re := by
  rw [score_transfer,trace_eq hm]


end JointAreaLaws.Loop
