import JointAreaLaws.Ray.Signal

/-! A parity detector for an entire exterior, with a flip on the first exterior spin and a symmetry acting on the last spin. Forgetting the source bit hides the detector from the buffer. -/
noncomputable section
namespace JointAreaLaws.Ray
open Real Finset Gibbs Matrix CkgGap Equiv Plane
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
abbrev Space (B C : Type) := (Bool × B) × C

def classicalBit (ρ : State (Space B C)) := ∀ x y : Space B C,x.1.1 ≠ y.1.1 → ρ.mat x y = 0

theorem positive {ρ : State (Space B C)} (h : classicalBit ρ) :
    ((forgetBit ρ).mat - (ρ.mat-(forgetBit ρ).mat)).PosSemidef := by
  let f : Space B C → Space B C := fun x => ((!x.1.1,x.1.2),x.2)
  have he : (forgetBit ρ).mat - (ρ.mat-(forgetBit ρ).mat) = ρ.mat.submatrix f f := by
    ext ⟨⟨a,i⟩,c⟩ ⟨⟨a',j⟩,c'⟩
    rw [Matrix.sub_apply,Matrix.sub_apply,blank_entry,submatrix_apply]
    by_cases e : a = a'
    · subst a';cases a <;> simp [f] <;> ring
    rw [if_neg e,h _ _ e,h _ _ (by simp [f,e])];simp
  rw [he];exact ρ.psd.submatrix _

structure Detector (B C : Type) where
  parity : B → ℂ
  sq : ∀ i,parity i * parity i = 1
  flip : C → C
  turn : Function.Involutive flip
  reflect : Equiv.Perm C

namespace Detector
variable (D : Detector B C)

def symmetry (ρ : State (Space B C)) :=
  ∀ a i j c,
    ρ.mat ((!a,i),D.reflect c) ((!a,j),D.flip (D.reflect c)) =
      -(D.parity i * D.parity j) * ρ.mat ((a,i),c) ((a,j),D.flip c)

def move (x : Space B C) : Space B C := (x.1,D.flip x.2)
def scale (x : Space B C) := bitSign x.1.1 * D.parity x.1.2
def test := mono D.move D.scale

omit [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] in
theorem twice : Function.Involutive D.move := by intro x;simp [move,D.turn x.2]

omit [Fintype B] [Fintype C] in
theorem adjoint : D.testᴴ = D.test := by
  refine mono_star D.twice fun x => ?_
  simp [scale,move,star_sign (D.sq _)]

theorem squared : D.test * D.test = 1 := by
  refine mono_sq D.twice fun x => ?_
  simp only [scale,move,mul_mul_mul_comm,bitSign_sq,D.sq,one_mul]

theorem unit (ρ : State (Space B C)) : neutral ρ.mat D.test = 1 := by
  rw [neutral,wr_mean,wl_mean,D.adjoint,D.squared,ρ.mean_one,Complex.one_re];norm_num

variable {D} {ρ : State (Space B C)}

theorem blank (h : D.symmetry ρ) (a i j c) :
    (forgetBit ρ).mat ((a,i),D.reflect c) ((a,j),D.flip (D.reflect c)) =
      -(D.parity i*D.parity j)*(forgetBit ρ).mat ((a,i),c) ((a,j),D.flip c) := by
  have h₁ := h true i j c
  have h₂ := h false i j c
  simp only [Bool.not_false,Bool.not_true] at h₁ h₂
  rw [blank_entry,blank_entry,if_pos rfl,if_pos rfl,h₁,h₂];ring

theorem vanishes (h : D.symmetry ρ) (x y : Bool × B) :
    (∑ c,D.scale (x,c)*(forgetBit ρ).mat (x,D.flip c) (y,c)) +
        (∑ c,(forgetBit ρ).mat (x,c) (y,D.flip c)*D.scale (y,c)) = 0 := by
  rw [← Equiv.sum_comp (show Equiv.Perm C from ⟨D.flip,D.flip,D.turn,D.turn⟩)
    (fun c => D.scale (x,c)*(forgetBit ρ).mat (x,D.flip c) (y,c))]
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  simp only [scale,Equiv.coe_fn_mk,D.turn _,← Finset.mul_sum,← Finset.sum_mul]
  by_cases he : a=b
  · subst b
    let f c := (forgetBit ρ).mat ((a,i),c) ((a,j),D.flip c)
    have he : (∑ c,f c) = -(D.parity i*D.parity j) * ∑ c,f c := by
      rw [Finset.mul_sum,← Equiv.sum_comp D.reflect f]
      exact sum_congr rfl fun c _ => blank h a i j c
    change bitSign a * D.parity i * (∑ c,f c) + (∑ c,f c) * (bitSign a * D.parity j) = 0
    generalize (∑ c,f c) = w at *
    linear_combination bitSign a * D.parity i * he - bitSign a * D.parity j * w * D.sq i
  simp [blank_entry,he]

theorem hide (h : D.symmetry ρ) : hidden (forgetBit ρ).mat D.test := by
  apply hide_trace
  ext x y
  simp only [matPtrace2,Matrix.add_apply,Matrix.zero_apply,test,mono_mul,mono_mul' D.twice,
    sum_add_distrib]
  exact vanishes h x y

theorem bound [Nonempty C] (h : D.symmetry ρ) (hp : ρ.Faithful) (hc : classicalBit ρ)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hw : d ≤ (ρ.mean D.test).re) :
    d^6/8388608 ≤ conditional ρ := by
  have ho := hide h
  rw [conditional_eq hp]
  refine loss_bound hp (blank_faithful hp) (positive hc) hd hd' D.test ?_
    (D.unit _).le ho
  rw [dotR_sub',pair_mean,pair_mean,D.adjoint,
    show ((forgetBit ρ).mean D.test).re = 0 from hidden_mean ho,sub_zero]
  exact hw
end Detector


end JointAreaLaws.Ray
