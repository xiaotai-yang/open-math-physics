import JointAreaLaws.Unroll.Contract

/-! Each site checks a pair of physical digits. Only the final site in a group additionally applies the transfer matrix. Multiplying the site matrices produces exactly the grouped contraction. -/
noncomputable section
namespace JointAreaLaws.Unroll
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine Wiring CkgGap
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Ribbon
variable {d R t : ℕ} {M : Mode} (j : Job M d R t)

variable {A : Type} [Fintype A] [DecidableEq A]

theorem diag_prod {n : ℕ} (P : Fin n → A → Prop) :
    (List.ofFn fun i => diagonal (fun a => truth (P i a))).prod =
      diagonal (fun a => truth (∀ i,P i a)) := by
  induction n with
  | zero => simp [diagonal_one]
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,ih,Matrix.diagonal_mul_diagonal]
    simp only [truth_mul,Fin.forall_fin_succ]

theorem diag_last {n : ℕ} (hn : 0 < n) (P : Fin n → A → Prop) (W : Op A) :
    (List.ofFn fun i => diagonal (fun a => truth (P i a)) *
      (if i.val+1=n then W else 1)).prod =
      diagonal (fun a => truth (∀ i,P i a)) * W := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← diag_prod,List.ofFn_succ',List.prod_concat,List.ofFn_succ',List.prod_concat]
    have he (i : Fin n) : ¬i.castSucc.val+1=n+1 := by simp;omega
    simp only [he,if_false,Matrix.mul_one,Fin.val_last,if_true,Matrix.mul_assoc]

def block (q : ℚ) (P : Chain j A) (g : Place j) (u v : Bond j A) :=
  Gaussian.times (Gaussian.times (Gaussian.real (localScale j q g)) (indicator (sameAux j g u.1)))
    (P g u.2 v.2 (weave u.1.1 v.1.1) (weave u.1.2 v.1.2))

def raw (hr : 0 < R) (q : ℚ) (P : Chain j A) (s : Fin j.n) (a b : ℕ) (u v : Bond j A) :=
  Gaussian.times (indicator (matchesAt j hr s a b u.1))
    (if s.val+1=stop j (group j hr s) then block j q P (group j hr s) u v else indicator (u=v))

variable (hr : 0 < R) (q : ℚ) (P : Chain j A) (x y : j.Λ.Config)

def slice (s : Fin j.n) :=
  matrix (raw j hr q P s (x (j.Λ.site s)).val (y (j.Λ.site s)).val)

theorem site (s : Fin j.n) :
    slice j hr q P x y s =
      diagonal (fun u : Bond j A => truth (matchesAt j hr s
        (x (j.Λ.site s)).val (y (j.Λ.site s)).val u.1)) *
        (if s.val+1=stop j (group j hr s) then matrix (block j q P (group j hr s)) else 1) := by
  ext u v
  rw [diagonal_mul,slice,Ribbon.matrix,Matrix.of_apply,raw,Gaussian.value_times,indicator_eq]
  split
  · rfl
  rw [Matrix.one_apply]
  by_cases h : u=v <;> simp [h]

theorem group_prod (g : Place j) :
    (interval j (slice j hr q P x y) g).prod = step j hr q P x y g := by
  let Q (i : Fin (length j g)) (u : Bond j A) :=
    let s := location j g i
    matchesAt j hr s (x (j.Λ.site s)).val (y (j.Λ.site s)).val u.1
  have he (i : Fin (length j g)) :
      slice j hr q P x y (location j g i) =
        diagonal (fun u => truth (Q i u)) *
          (if i.val+1=length j g then matrix (block j q P g) else 1) := by
    rw [site,group_location]
    simp only [is_final];rfl
  unfold interval
  simp_rw [he]
  rw [diag_last (length_pos j hr g) Q]
  ext u v
  simp only [diagonal_mul,Ribbon.matrix,Matrix.of_apply,block,Gaussian.value_times,Gaussian.value_real,
    indicator_eq,step,layer,Matrix.smul_apply,smul_eq_mul,portion,selects,← truth_mul]
  change truth (matchesGroup j hr x y g u.1) * _ = _
  ring

theorem trace_eq :
    trace (List.ofFn (slice j hr q P x y)).prod = Normalize.output j hr q (result j P) x y := by
  rw [interval_product j hr]
  simp_rw [group_prod]
  rw [← Loop.trace_eq (Normalize.row_pos j)]
  exact total j hr q P x y


end JointAreaLaws.Unroll
