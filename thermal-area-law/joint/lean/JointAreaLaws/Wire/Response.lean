import JointAreaLaws.Wire.Vectors
import JointAreaLaws.Plane.Parity

/-! The ground space is one-dimensional. An odd commutator solution
therefore produces a response vector orthogonal to the ground space. -/
noncomputable section
namespace JointAreaLaws.Wire
open Gibbs Matrix Finset Real Lower
open scoped Matrix.Norms.L2Operator
variable {X : Type} [Fintype X] [DecidableEq X] {g : ℝ}

namespace Gapped
variable (D : Gapped X g)

theorem unit_len : len D.Ω = 1 := by
  rw [← sq_eq_sq₀ (len_nn _) zero_le_one,len_sq,D.mass_ground,one_pow]

theorem ground_ne : D.Ω ≠ 0 := by
  intro h;have he := D.mass_ground;rw [h,mass_zero] at he;norm_num at he

def component (v : X → ℂ) := v - pair D.Ω v • D.Ω

theorem component_orth (v : X → ℂ) : pair D.Ω (D.component v) = 0 := by
  rw [component,pair_sub',pair_smul',show pair D.Ω D.Ω = 1 from D.normal,mul_one,sub_self]

theorem component_decomp (v : X → ℂ) : pair D.Ω v • D.Ω + D.component v = v :=
  add_sub_cancel _ _

theorem simple {v : X → ℂ} (h : D.H.mat *ᵥ v = 0) : v = pair D.Ω v • D.Ω := by
  have hw : D.H.mat *ᵥ D.component v = 0 := by
    rw [component,mulVec_sub,h,mulVec_smul,D.ground,smul_zero,sub_zero]
  have he := D.perp _ (D.component_orth v)
  rw [form_eq,hw,pair_zero,Complex.zero_re,mul_zero] at he
  exact sub_eq_zero.mp (by_contra fun hn => he.not_gt (mass_pos hn))

theorem eigen_sign {P : Op X} (hc : Commute P D.H.mat) (hs : P*P=1) :
    ∃ p : ℂ, p*p = 1 ∧ P *ᵥ D.Ω = p • D.Ω := by
  let p := pair D.Ω (P *ᵥ D.Ω)
  have ht : P *ᵥ D.Ω = p • D.Ω := D.simple (by
    rw [mulVec_mulVec,← hc.eq,← mulVec_mulVec,D.ground,mulVec_zero])
  have hu : D.Ω = (p*p) • D.Ω := by
    calc
      _ = P *ᵥ P *ᵥ D.Ω := by rw [mulVec_mulVec,hs,one_mulVec]
      _ = _ := by rw [ht,mulVec_smul,ht,smul_smul]
  have hp := congrArg (pair D.Ω) hu
  rw [pair_smul',show pair D.Ω D.Ω = 1 from D.normal,mul_one] at hp
  exact ⟨p,hp.symm,ht⟩

theorem odd_zero {P Y : Op X} (hc : Commute P D.H.mat) (hs : P*P=1)
    (hh : Pᴴ = P) (ht : Anti P Y) : pair D.Ω (Y *ᵥ D.Ω) = 0 := by
  obtain ⟨p,hp,he⟩ := D.eigen_sign hc hs
  have hz := pair_adj P D.Ω (Y *ᵥ D.Ω)
  rw [hh,mulVec_mulVec,ht,neg_mulVec,← mulVec_mulVec,he,mulVec_smul,pair_smul,
    Plane.star_sign hp,← neg_smul,pair_smul'] at hz
  have hu : p ≠ 0 := fun h => by rw [h,zero_mul] at hp;exact zero_ne_one hp
  apply mul_left_cancel₀ hu
  rw [mul_zero]
  linear_combination hz / 2

end Gapped

structure Response (D : Gapped X g) (A : Op X) (v : X → ℂ) : Prop where
  herm : A.IsHermitian
  orth : pair D.Ω v = 0
  eq : D.H.mat *ᵥ v = A *ᵥ D.Ω

namespace Response
variable {D : Gapped X g} {A B : Op X} {u v : X → ℂ}

theorem of_commutator {P : Op X} (hc : Commute P D.H.mat) (hs : P*P=1) (hh : Pᴴ=P)
    (Y : Op X) (hy : Anti P Y) (he : D.H.mat*Y-Y*D.H.mat=A) (ha : A.IsHermitian) :
    Response D A (Y *ᵥ D.Ω) := by
  refine ⟨ha,D.odd_zero hc hs hh hy,?_⟩
  rw [← he,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,D.ground,mulVec_zero,sub_zero]

theorem add (h : Response D A u) (k : Response D B v) : Response D (A+B) (u+v) :=
  ⟨h.herm.add k.herm,by rw [pair_add',h.orth,k.orth,add_zero],by rw [mulVec_add,add_mulVec,h.eq,k.eq]⟩

theorem scale (h : Response D A u) (a : ℝ) : Response D ((a:ℂ) • A) ((a:ℂ) • u) :=
  ⟨h.herm.smul (by simp [IsSelfAdjoint]),by rw [pair_smul',h.orth,mul_zero],
    by rw [mulVec_smul,smul_mulVec,h.eq]⟩

theorem centered (h : Response D A u) : pair D.Ω (A *ᵥ D.Ω) = 0 := by
  rw [← h.eq,← pair_selfadj D.H.hermitian,D.ground,zero_pair]

theorem energy_val (h : Response D A u) :
    form D.H.mat u = (pair u (A *ᵥ D.Ω)).re := by rw [form_eq,h.eq]

theorem size (h : Response D A u) : len u ≤ g*‖A‖ := by
  have ht := D.perp u h.orth
  rw [← len_sq,h.energy_val] at ht
  have hm := len_op A D.Ω
  rw [D.unit_len,mul_one] at hm
  have hu := (Complex.re_le_norm _).trans ((pair_cauchy u (A *ᵥ D.Ω)).trans
    (mul_le_mul_of_nonneg_left hm (len_nn _)))
  have hg := D.pos
  by_contra! he
  have hv : 0 < len u := lt_of_le_of_lt (by positivity) he
  nlinarith [mul_lt_mul_of_pos_left he hv,mul_le_mul_of_nonneg_left hu hg.le]

theorem energy_bound (h : Response D A u) : form D.H.mat u ≤ g*‖A‖^2 := by
  rw [h.energy_val]
  apply (Complex.re_le_norm _).trans ((pair_cauchy _ _).trans ?_)
  have hm := len_op A D.Ω
  rw [D.unit_len,mul_one] at hm
  exact (mul_le_mul h.size hm (len_nn _) (mul_nonneg D.pos.le (norm_nonneg _))).trans_eq (by ring)

end Response
end JointAreaLaws.Wire
