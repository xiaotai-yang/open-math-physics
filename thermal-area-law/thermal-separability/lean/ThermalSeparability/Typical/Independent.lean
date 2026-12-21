import ThermalSeparability.Typical.Parallel

/-! The logarithm of the replicated Gibbs state is a sum of embedded
one-copy logarithms. Every embedding respects the same cut schedule. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

open JointAreaLaws.Lower
variable {F G : Type} [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
  {m : ℕ} {P : Powers.Site A} {Q : Powers.Site B} {e : B ≃ (Fin m → A)}

def place (e : B ≃ (Fin m → A)) (i : Fin m) : Op A →⋆ₐ[ℂ] Op B :=
  (renameOp e).comp (onFactor (Equiv.funSplitAt i A))

theorem place_eq (e : B ≃ (Fin m → A)) (i : Fin m) (X : Op A) :
    place e i X = renameOp e (oneFactor i X) := by
  rw [Decode.factor_ident];rfl

theorem place_log {ρ : State A} (h : ρ.Faithful) (e : B ≃ (Fin m → A)) :
    ((many m ρ).relabel e).eval log = ∑ i, place e i (ρ.eval log) := by
  rw [State.relabel_eval,many,Decode.ensemble_log _ (fun _ => h)]
  simp only [place_eq,←map_sum]
  rfl

theorem Parallel.inside (v : Parallel P Q e) {X : Op A} (h : P.Contains X) (i : Fin m) :
    Q.Contains (place e i X) := by
  obtain ⟨M,rfl⟩ := h
  refine ⟨place v.l i M,?_⟩
  rw [place_eq,place_eq,oneFactor,oneFactor,←v.tensor_inc]
  simp only [apply_ite P.inc,map_one]

omit [DecidableEq A] in
theorem tensor_commutes {X Y : Fin m → Op A} (h : ∀ i, Commute (X i) (Y i)) :
    Commute (tensor X) (tensor Y) := by
  change tensor X * tensor Y = tensor Y * tensor X
  rw [tensor_mul,tensor_mul]
  exact congrArg tensor (funext fun i => (h i).eq)

theorem Parallel.outside (v : Parallel P Q e) {X : Op A} (h : P.Outside X) (i : Fin m) :
    Q.Outside (place e i X) := by
  have atom (a b : Q.L) : Commute (place e i X) (Q.inc (Matrix.single a b 1)) := by
    rw [place_eq,v.matrix_unit]
    apply Commute.map
    apply tensor_commutes
    intro j
    split
    · exact h _
    · exact Commute.one_left _
  intro M
  change place e i X * Q.inc M = Q.inc M * place e i X
  rw [matrix_eq_sum_single M]
  simp only [map_sum,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have he := congrArg (fun D => M a b • D) (atom a b).eq
  dsimp only at he
  rwa [←Matrix.mul_smul,←Matrix.smul_mul _ (Q.inc _),←map_smul Q.inc,smul_single,smul_eq_mul,mul_one] at he

def simultaneous (m : ℕ) (A B : Type) :=
  Decode.together (Fin m) A B

def blockState (m : ℕ) (ρ : State (A × B)) :=
  (many m ρ).relabel (simultaneous m A B)

def spectator (m : ℕ) (A B : Type) :=
  zip (Equiv.refl (Fin m → A)) (simultaneous m A B)

theorem block_faithful {ρ : State (A × B)} (h : ρ.Faithful) (m : ℕ) : (blockState m ρ).Faithful :=
  faithful_relabel (Decode.ensemble_faithful (fun _ => h)) _

theorem block_right (ρ : State (A × B)) (m : ℕ) :
    (many m (right ρ)).mat = (right (blockState m ρ)).mat :=
  (Decode.ensemble_back (fun _ : Fin m => ρ)).symm

theorem many_root (m : ℕ) (ρ : State A) :
    (many m ρ).eval sqrt = tensor (fun _ => ρ.eval sqrt) := by
  have hs (x : Fin m → A) : √(∏ i, ρ.p (x i)) = ∏ i, √(ρ.p (x i)) :=
    Real.sqrt_prod _ (fun _ _ => ρ.pos _)
  simp only [many,Decode.ensemble,State.eval,hs,
    Complex.ofReal_prod]
  rw [←tensor_diag (fun (_ : Fin m) x => (√(ρ.p x):ℂ)),tensor_star,tensor_mul,tensor_mul]

theorem block_output (m : ℕ) (ρ : State (A × B)) :
    ((many m (output ρ)).relabel (spectator m A B)).mat = (output (blockState m ρ)).mat := by
  rw [State.relabel_mat,output_mat,blockState,State.relabel_eval,many_root,many,Decode.ensemble_mat]
  simp only [output_mat]
  ext i j : 1
  simp only [submatrix_apply,gram,Matrix.mul_apply,conjTranspose_apply,fold,of_apply,tensor_entry,
    Fintype.prod_sum,star_prod,←prod_mul_distrib]
  rfl

end ThermalSeparability.Typical
