import JointAreaLaws.Distill.Typical

/-! A mixed state can be presented by any pure-state ensemble.
The error of an LOCC protocol depends only on its density matrix,
including when the input is a tensor power. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs
variable {A B X Y C L : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [Fintype L] [DecidableEq L]

structure Mix (A B X : Type) [Fintype A] [Fintype B] [Fintype X] where
  p : X → ℝ
  pos : ∀ i,0 ≤ p i
  total : ∑ i,p i = 1
  ket : X → Vec A B
  norm : ∀ i,mass (ket i) = 1

def moment (p : X → ℝ) (u : X → C → ℂ) (a b : C) :=
  ∑ x,(p x:ℂ)*u x a*star (u x b)

def Mix.mat (M : Mix A B X) : Op (A × B) := Matrix.of (moment M.p M.ket)

def present [DecidableEq X] (ρ : State X) (e : A × B ≃ X) : Mix A B X where
  p := ρ.p
  pos := ρ.pos
  total := ρ.sum
  ket i := column ρ i ∘ e
  norm i := (e.sum_comp (fun x => ‖column ρ i x‖^2)).trans (norm_column _ _)

theorem present_mat [DecidableEq X] [DecidableEq A] [DecidableEq B] (ρ : State X) (e : A × B ≃ X) :
    (present ρ e).mat = (ρ.relabel e).mat := by
  rw [State.relabel_mat]
  ext a b
  change moment ρ.p (fun x => column ρ x ∘ e) a b = ρ.mat (e a) (e b)
  rw [State.mat,State.eval,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  change (ρ.p i:ℂ)*ρ.U (e a) i * _ = ρ.U (e a) i * (ρ.p i:ℂ) * _
  rw [mul_comm (ρ.p i:ℂ)]
  rfl

variable {E F : Type} [Fintype E]

theorem linear_formula (T : (E → ℂ) →ₗ[ℂ] (F → ℂ)) (v : E → ℂ) (f : F)
    [DecidableEq E] : T v f = ∑ i,v i*T (Pi.single i 1) f := by
  have h : ∑ i,v i • (Pi.single i (1:ℂ) : E → ℂ) = v := by
    funext j; simp [sum_apply,Pi.single_apply]
  conv_lhs => rw [← h,map_sum]
  simp only [sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

theorem moment_linear (T : (E → ℂ) →ₗ[ℂ] (F → ℂ))
    (p : X → ℝ) (u : X → E → ℂ) [DecidableEq E] (a b : F) :
    moment p (fun x => T (u x)) a b =
      ∑ i, ∑ j,moment p u i j * (T (Pi.single i 1) a * star (T (Pi.single j 1) b)) := by
  unfold moment
  simp_rw [linear_formula T (u _) a,linear_formula T (u _) b]
  simp only [star_sum,star_mul',mul_sum,sum_mul]
  conv_rhs => arg 2; ext i;rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem moment_map (T : (E → ℂ) →ₗ[ℂ] (F → ℂ))
    {p : X → ℝ} {u : X → E → ℂ} {q : Y → ℝ} {w : Y → E → ℂ}
    (h : ∀ a b, moment p u a b = moment q w a b) :
    ∀ a b, moment p (fun x => T (u x)) a b = moment q (fun y => T (w y)) a b := by
  classical
  intro a b
  rw [moment_linear,moment_linear]; simp only [h]

theorem mean_sq (p : X → ℝ) (u : X → E → ℂ) :
    ∑ i,p i * mass (u i) = ∑ a,(moment p u a a).re := by
  simp only [mass,mul_sum,moment,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_comm (u i a),← pairing_self, pairing,Complex.mul_re (p i:ℂ),
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- The hidden ensemble index is never supplied to the parties. -/
theorem LOCC.average {O : Type} [Fintype O] [DecidableEq O] {f : Vec A B → ℝ}
    (hf : LOCC O f) {p : X → ℝ} {u : X → Vec A B} {q : Y → ℝ} {w : Y → Vec A B}
    (h : ∀ a b, moment p u a b = moment q w a b) :
    ∑ i,p i * f (u i) = ∑ j,q j * f (w j) := by
  induction hf with
  | stop =>
    let T := Instrument.linear (rest (O := O)) (by
      intro v z c
      rw [rest,rest,rest,br_add,br_scale,add_div,add_smul,mul_div_assoc,← smul_smul,smul_sub]
      abel)
    rw [mean_sq,mean_sq]
    exact sum_congr rfl fun i _ => congrArg Complex.re (moment_map T h i i)
  | round P Q g h' ih =>
    simp only [mul_sum]
    rw [sum_comm,sum_comm (s := (univ : Finset Y))]
    refine sum_congr rfl fun i _ => ?_
    let T := Instrument.linear (P.both Q i) (P.both_add Q i)
    exact ih i (moment_map T h)

end JointAreaLaws.Distill
