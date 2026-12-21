import JointAreaLaws.Scan.Reduce
import JointAreaLaws.Kernel.Paths

/-! One shared matrix pair per level suffices for dyadic doubling. The scan decisions at a level depend only on small matrices from the preceding level. -/
noncomputable section
namespace JointAreaLaws.Scan
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Kernel
abbrev Small (d : ℕ) (X : Type) := Table (Fin d) (Fin d) X
abbrev PairIndex (d : ℕ) := Fin d × Fin d
abbrev Merge (d : ℕ) := Matrix (PairIndex d) (Fin d) ℂ

structure Level (d : ℕ) where
  left : Merge d
  right : Merge d

variable {d n r : ℕ} {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] [NeZero d]
    {δ ε s : ℝ} {M : Small d X} {T : ℕ → Level d}

def values (M : Small d X) (T : ℕ → Level d) : ℕ → Small d X
  | 0 => M
  | i+1 =>
    let P := values M T i
    compress (join P P) (T i).left (T i).right

def code (f : ℕ → Merge d) : (n : ℕ) → Matrix (Path (Fin d) n) (Fin d) ℂ
  | 0 => (1:Op (Fin d))
  | i+1 => (code f i ⊗ₖ code f i)*f i

def left (T : ℕ → Level d) (n : ℕ) := code (fun i => (T i).left) n
def right (T : ℕ → Level d) (n : ℕ) := code (fun i => (T i).right) n

def Valid (M : Small d X) (T : ℕ → Level d) (δ : ℝ) (n : ℕ) :=
  ∀ i < n,
    let P := values M T i
    Scanned (slices (join P P)) δ (T i).left ∧
    Scanned (adj (slices (join P P))) δ (T i).right

omit [DecidableEq X] [Nonempty X] [NeZero d] in
theorem run_exists (M : Small d X) (hd : 0 < δ) (n : ℕ) :
    ∃ T,Valid M T δ n := by
  classical
  have hex (P : Small d X) : ∃ t : Level d,Scanned (slices (join P P)) δ t.left ∧
      Scanned (adj (slices (join P P))) δ t.right := by
    obtain ⟨L,hL⟩ := scanned (slices (join P P)) d hd
    obtain ⟨R,hR⟩ := scanned (adj (slices (join P P))) d hd
    exact ⟨⟨L,R⟩,hL,hR⟩
  choose t ht using hex
  let f (P : Small d X) := compress (join P P) (t P).left (t P).right
  let T (i) := t (f^[i] M)
  have he (i : ℕ) : values M T i = f^[i] M := by
    induction i with
    | zero => rfl
    | succ i ih => rw [values,ih,Function.iterate_succ_apply']
  refine ⟨T,?_⟩
  intro i _
  rw [he]
  exact ht _

omit [Nonempty X] [NeZero d] in
theorem size_zero (M : Table (Fin d) (Fin d) X) : size (M-M) = 0 := by
  simp [size]

omit [Nonempty X] [NeZero d] in
theorem decode {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {P : Table A B X} {U : Matrix A (Fin d) ℂ} {V : Matrix B (Fin d) ℂ}
    (h : Stage P U V M s ε 0) : M = push Uᴴ Vᴴ P := by
  have ht := h.small
  rw [zero_mul] at ht
  have hh := size_sq (M-push Uᴴ Vᴴ P)
  rw [le_antisymm ht (size_nn _),sq,zero_mul] at hh
  have hz := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)).mp hh.symm
  funext a b
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp (hz a (mem_univ _)) b (mem_univ _))))

theorem iterate (h : Valid M T δ n) (hd : 0 < δ) (hr : 0 < r)
    (hg : Fintype.card X^2*(r-1) ≤ d)
    (hb : (Fintype.card X:ℝ)^2*(4*d*δ) ≤ ε) (he : 4^n*ε ≤ 1)
    (hs : 0 ≤ s) (hm : size M ≤ exp s)
    (ht : ∀ i ≤ n,∀ x y, Thin (sheet (multiply M i) x y) r (δ/2)) :
    Stage (multiply M n) (left T n) (right T n) (values M T n) (ticks n*s) (4^n*ε) 0 := by
  have he0 : 0 ≤ ε := le_trans (by positivity) hb
  induction n with
  | zero =>
    rw [ticks,Nat.cast_one,one_mul,pow_zero,one_mul]
    exact Stage.start (N := M) (ε := ε) hs hm ((size_zero _).trans_le he0) (size_zero _).le
  | succ n ih =>
    have hu := ih (fun i hi => h i (by omega))
      (le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
        (Nat.le_succ n)) he0) he) (fun i hi => ht i (by omega))
    let P := values M T n
    have hh (x y : X) : Thin (sheet (join P P) x y) r (δ/2) := by
      unfold P
      rw [decode hu,← double,sheet_push,conjTranspose_kronecker,conjTranspose_conjTranspose,
        ← conjTranspose_kronecker]
      exact (ht (n+1) le_rfl x y).restrict (twice hu.left) (twice hu.right)
    have hk := reduce hd hr hg hh (h n (by omega)).1 (h n (by omega)).2
    let Q := compress (join P P) (T n).left (T n).right
    have ha : 4^n*ε ≤ 1 := by rw [pow_succ] at he;linarith
    have hdrop := mul_le_mul_of_nonneg_left (hk.drop hd.le)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.sqrt_mul_self
      (Nat.cast_nonneg (α := ℝ) d)] at hdrop
    have hp := hu.advance ha zero_le_one hk.left.small hk.right.small Q (size_zero _).le
      (hdrop.trans (by
        apply le_trans _ (hb.trans (le_mul_of_one_le_left he0 (one_le_pow₀ (by norm_num))))
        exact le_of_eq (by ring)))
    rw [mul_zero] at hp
    rw [ticks,Nat.cast_add,add_mul,pow_succ',mul_assoc]
    exact hp


end JointAreaLaws.Scan
