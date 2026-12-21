import JointAreaLaws.Kernel.Stage
import JointAreaLaws.Kernel.Transfer

/-! A dyadic tree of time labels. The tree has exponentially many leaves and one shared table per level. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {A B X : Type}

def ticks : ℕ → ℕ
  | 0 => 1
  | k+1 => ticks k + ticks k

theorem ticks_eq (n : ℕ) : ticks n = 2^n := by
  induction n with
  | zero => simp [ticks]
  | succ n h => rw [ticks,h,pow_succ,mul_two]

theorem ticks_pos (n : ℕ) : 0 < ticks n := by rw [ticks_eq];positivity

def Path (A : Type) : ℕ → Type
  | 0 => A
  | k+1 => Path A k × Path A k

instance instFintypePath [Fintype A] : ∀ n : ℕ,Fintype (Path A n)
  | 0 => inferInstanceAs (Fintype A)
  | k+1 => letI := instFintypePath k; inferInstanceAs (Fintype (Path A k × Path A k))

instance instDecidableEqPath [DecidableEq A] : ∀ n : ℕ,DecidableEq (Path A n)
  | 0 => inferInstanceAs (DecidableEq A)
  | k+1 => letI := instDecidableEqPath k; inferInstanceAs (DecidableEq (Path A k × Path A k))

instance instNonemptyPath [Nonempty A] : ∀ n : ℕ,Nonempty (Path A n)
  | 0 => inferInstanceAs (Nonempty A)
  | k+1 => letI := instNonemptyPath k; inferInstanceAs (Nonempty (Path A k × Path A k))

def flat (A : Type) : ∀ n, Path A n ≃ (Fin (ticks n) → A)
  | 0 => (Equiv.funUnique (Fin 1) A).symm
  | k+1 => (prodCongr (flat A k) (flat A k)).trans (Fin.appendEquiv _ _)

def multiply [Fintype X] (P : Table A B X) : ∀ n, Table (Path A n) (Path B n) X
  | 0 => P
  | k+1 => join (multiply P k) (multiply P k)

def weights (l : A → ℝ) : ∀ n, Path A n → ℝ
  | 0 => l
  | k+1 => fun p => weights l k (Prod.fst p) * weights l k (Prod.snd p)

theorem weights_sum [Fintype A] (l : A → ℝ) (n : ℕ) :
    ∑ a, weights l n a ^ 2 = (∑ a, l a ^ 2)^ticks n := by
  induction n with
  | zero => rw [ticks,pow_one];rfl
  | succ n ih =>
    rw [ticks,pow_add,← ih,Finset.sum_mul_sum]
    exact Fintype.sum_prod_type (fun p : Path A n × Path A n => (weights l n p.1 * weights l n p.2)^2)
      |>.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_pow _ _ _)

theorem weights_eq (l : A → ℝ) (n : ℕ) (a : Path A n) :
    weights l n a = ∏ i,l (flat A n a i) := by
  induction n with
  | zero => change l a = ∏ _i : Fin 1,l a;rw [Fintype.prod_unique]
  | succ n ih =>
    change weights l n (Prod.fst a) * weights l n (Prod.snd a) =
      ∏ i : Fin (ticks n+ticks n), l (Fin.append (flat A n (Prod.fst a)) (flat A n (Prod.snd a)) i)
    rw [Fin.prod_univ_add,ih,ih]
    simp only [Fin.append_left,Fin.append_right]

theorem multiply_eq [Fintype X] [DecidableEq X] (P : Table A B X) (n : ℕ)
    (a : Path A n) (b : Path B n) :
    multiply P n a b = (List.ofFn (fun i => P (flat A n a i) (flat B n b i))).prod := by
  induction n with
  | zero =>
    change P a b = (List.ofFn (fun _ : Fin 1 => P a b)).prod
    simp
  | succ n ih =>
    change multiply P n (Prod.fst a) (Prod.fst b) * multiply P n (Prod.snd a) (Prod.snd b) =
      (List.ofFn (fun i : Fin (ticks n+ticks n) =>
        P (Fin.append (flat A n (Prod.fst a)) (flat A n (Prod.snd a)) i)
          (Fin.append (flat B n (Prod.fst b)) (flat B n (Prod.snd b)) i))).prod
    rw [ih,ih,List.ofFn_add,List.prod_append]
    simp only [Fin.append_left',Fin.append_right]

theorem multiply_scale [Fintype X] (P : Table A B X) (l : A → ℝ) (r : B → ℝ) (n : ℕ) :
    multiply (scale P l r) n = scale (multiply P n) (weights l n) (weights r n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [multiply,ih,multiply]
    funext a b
    simp only [scale,join,weights,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]
    congr 1;ring


end JointAreaLaws.Kernel
