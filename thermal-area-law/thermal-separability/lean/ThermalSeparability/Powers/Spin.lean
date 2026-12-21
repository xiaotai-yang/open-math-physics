import ThermalSeparability.Powers.Triangle

/-!
Rotate successively by the marginal powers. At a positive real
parameter this is conjugation by an optimizing product. At an
imaginary parameter it is conjugation by an ordered unitary.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {ρ : State A} {t w : ℝ} {z : ℂ} {P : Site A} {S T : Plan A} {F : Word A}

def spin (ρ : State A) (t w : ℝ) (z : ℂ) : Plan A → Op A → Op A
  | [], X => X
  | s::S, X => spin ρ t w z S (turn s.D ρ (↑(s.u t/w)*z) X)

def path (ρ : State A) (t w : ℝ) (z : ℂ) (S : Plan A) :=
  (S.map fun s => liftPower s.D ρ (↑(s.u t/w)*z)).prod

theorem spin_append (ρ : State A) (t w : ℝ) (z : ℂ) (S T : Plan A) (X : Op A) :
    spin ρ t w z (S++T) X = spin ρ t w z T (spin ρ t w z S X) := by
  induction S generalizing X with
  | nil => rfl
  | cons s S ih => exact ih _

theorem spin_zero (h : ρ.Faithful) (t w : ℝ) (S : Plan A) (X : Op A) :
    spin ρ t w 0 S X = X := by
  induction S with
  | nil => rfl
  | cons s S ih => rw [spin,mul_zero,turn_zero h,ih]

theorem spin_star (ρ : State A) (t w : ℝ) (z : ℂ) (S : Plan A) (X : Op A) :
    (spin ρ t w z S X)ᴴ = spin ρ t w (-star z) S Xᴴ := by
  induction S generalizing X with
  | nil => rfl
  | cons s S ih =>
    rw [spin,ih,turn_star,spin,StarMul.star_mul,show star (↑(s.u t/w):ℂ) = ↑(s.u t/w) by simp,mul_neg,mul_comm (star z)]

theorem spin_derivable (h : ρ.Faithful) (t w : ℝ) (S : Plan A)
    {M : ℂ → Op A} (hM : Differentiable ℂ M) :
    Differentiable ℂ (fun z => spin ρ t w z S (M z)) := by
  induction S generalizing M with
  | nil => exact hM
  | cons s S ih => exact ih (turn_diff h s.D ((differentiable_const _).mul differentiable_id) hM)

theorem path_unit (h : ρ.Faithful) (t w : ℝ) (z : ℂ) (S : Plan A) :
    IsUnit (path ρ t w z S) := by
  refine List.prod_isUnit fun _ k => ?_
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp k
  exact lp_unit h _ _

theorem path_spin (h : ρ.Faithful) (t w : ℝ) (z : ℂ) (S : Plan A) (X : Op A) :
    spin ρ t w z S X = (path ρ t w z S)⁻¹ * X * path ρ t w z S := by
  induction S generalizing X with
  | nil => simp [path,spin]
  | cons s S ih =>
    rw [spin,ih]
    simp only [turn,path,List.map_cons,List.prod_cons,Matrix.mul_inv_rev,lp_inverse h,Matrix.mul_assoc]

theorem Matches.turn {f : Factor A} (h : Matches ρ t f) (hp : ρ.Faithful) (X : Op A) :
    f.op⁻¹ * X * f.op = turn f.tag.D ρ (f.tag.u t) X := by
  have he : f.op = (exp (f.amount t):ℂ) • liftPower f.tag.D ρ (f.tag.u t) := by
    unfold Factor.op
    rw [h.power hp,map_smul];rfl
  apply (f.unit h.1).mul_left_cancel
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,mul_inv (f.unit h.1),one_mul,he,
    Powers.turn,Matrix.smul_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,lp_mul,add_neg_cancel,lp_zero hp,
    one_mul,Matrix.mul_smul]

theorem Fitted.spin (h : Fitted ρ t F) (hp : ρ.Faithful) (hw : 0 < w) (X : Op A) :
    (product F)⁻¹ * X * product F = spin ρ t w w (shape F) X := by
  induction F generalizing X with
  | nil => simp [Powers.spin]
  | cons f F ih =>
    have hf := h f List.mem_cons_self
    have hg : Fitted ρ t F := fun g h' => h g (List.mem_cons_of_mem _ h')
    rw [shape_cons,Powers.spin,← Complex.ofReal_mul,div_mul_cancel₀ _ hw.ne',←hf.turn hp,←ih hg,
      product_cons,Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]

theorem spin_inside (m : ∀ s ∈ S, s.D.Before P) (k : P.Contains X) :
    P.Contains (spin ρ t w z S X) := by
  induction S generalizing X with
  | nil => exact k
  | cons s S ih =>
    apply ih (fun u hu => m u (List.mem_cons_of_mem _ hu))
    exact ((m s List.mem_cons_self _).mul k).mul (m s List.mem_cons_self _)

theorem spin_drop (h : ρ.Faithful) (k : Nested S) (m : ∀ s ∈ S, s.D.Contains X) :
    ρ.mean (spin ρ t w z S X) = ρ.mean X := by
  induction S generalizing X with
  | nil => rfl
  | cons s S ih =>
    rw [Nested,List.pairwise_cons] at k
    have hm : s.D.Contains X := m s List.mem_cons_self
    rw [spin,ih k.2 (fun u hu => (turn_inside hm _ _).mono (k.1 u hu)),turn_mean h hm]

def gap (S : Plan A) (t w : ℝ) (ρ : State A) (X : Op A) (z : ℂ) :=
  ρ.mean (spin ρ t w z S X) - ρ.mean X

theorem gap_diff (h : ρ.Faithful) (S : Plan A) (t w : ℝ) (X : Op A) :
    Differentiable ℂ (gap S t w ρ X) :=
  (mean_diff ρ (spin_derivable h t w S (differentiable_const X))).sub (differentiable_const _)

theorem gap_star (h : X.IsHermitian) (S : Plan A) (t w : ℝ) (ρ : State A) (z : ℂ) :
    star (gap S t w ρ X z) = gap S t w ρ X (-star z) := by
  rw [gap,star_sub,← State.mean_star,← State.mean_star,spin_star,h.eq];rfl

end ThermalSeparability.Powers
