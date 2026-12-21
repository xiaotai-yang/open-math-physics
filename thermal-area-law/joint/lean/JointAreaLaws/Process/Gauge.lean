import JointAreaLaws.Sampling.HalfPlane
import JointAreaLaws.Sharp.Errors
import JointAreaLaws.Replica.Gap

/-! A linear test formulation of error for a full time history. It is stable under arbitrary insertions on disjoint factors. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

def Bound (S : X → Prop) (x : X) (a : ℝ) :=
  ∀ (f : X →ₗ[ℂ] ℂ) (M : ℝ),0 ≤ M → (∀ y,S y → ‖f y‖ ≤ M) → ‖f x‖ ≤ a*M

variable {S : X → Prop} {a b : ℝ} {x y : X}

theorem atom (h : S x) : Bound S x 1 := fun _ M _ hf => (hf x h).trans_eq (one_mul M).symm

theorem Bound.mono (h : Bound S x a) (hab : a ≤ b) : Bound S x b :=
  fun f M hm hf => (h f M hm hf).trans (mul_le_mul_of_nonneg_right hab hm)

theorem Bound.add (h : Bound S x a) (k : Bound S y b) : Bound S (x+y) (a+b) := by
  intro f M hm hf
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h _ _ hm hf) (k _ _ hm hf))

theorem Bound.smul (h : Bound S x a) (c : ℂ) : Bound S (c • x) (‖c‖*a) := by
  intro f M hm hf
  rw [map_smul,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ _ hm hf) (norm_nonneg _)

theorem Bound.map {T : Y → Prop} (h : Bound S x a) (g : X →ₗ[ℂ] Y)
    (hg : ∀ x,S x → Bound T (g x) b) (hb : 0 ≤ b) :
    Bound T (g x) (a*b) := by
  intro f M hm hf
  rw [mul_assoc]
  exact h (f.comp g) _ (mul_nonneg hb hm) fun y hy => hg y hy _ _ hm hf

theorem Bound.sum {I : Type} (s : Finset I) (v : I → X) (c : I → ℝ)
    (h : ∀ i ∈ s,Bound S (v i) (c i)) : Bound S (∑ i ∈ s,v i) (∑ i ∈ s,c i) := by
  intro f M hm hf
  rw [map_sum,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi _ _ hm hf)

open Sampling

def sample (D : ℝ) (z : ℂ) (k : ℕ) (F : ℂ → X) : X :=
  ∑ i ∈ range (2*k+1),factor k (2*k) i (image D z) • F (node D (2*k) i)

theorem sample_error {F : ℂ → X} {D v : ℝ} {z : ℂ} {k : ℕ}
    (hD : 0 < D) (hz : 0 < z.re) (hk : gap D z*(v+gap D z) ≤ k)
    (hv : 2*v ≤ k) (hp : 0 < k)
    (hf : ∀ f : X →ₗ[ℂ] ℂ,Differentiable ℂ (fun z => f (F z)))
    (hs : ∀ z : ℂ,0 < z.re → S (F z)) :
    Bound S (sample D z k F - F z) (2*exp (-v)) := by
  intro f M hm h
  rw [map_sub,sample,map_sum]
  have he := approximate hD hz hk hv hp (hf f) (fun t ht => h _ (hs t ht))
  simp only [approx,mul_comm (f _)] at he
  simp only [map_smul,smul_eq_mul]
  exact he

theorem sample_perturb {F : ℂ → X} {D v : ℝ} {z : ℂ} {k : ℕ} (V : ℕ → X)
    (hD : 0 < D) (hz : 0 < z.re) (hk : gap D z*(v+gap D z) ≤ k)
    (hv : 2*v ≤ k) (hp : 0 < k)
    (hf : ∀ f : X →ₗ[ℂ] ℂ,Differentiable ℂ (fun z => f (F z)))
    (hs : ∀ z : ℂ,0 < z.re → S (F z))
    (ha : 0 ≤ a) (he : ∀ i ≤ 2*k, Bound S (V i-F (node D (2*k) i)) a) :
    Bound S ((∑ i ∈ range (2*k+1),factor k (2*k) i (image D z) • V i) - F z)
      (2^(29*k)*a + 2*exp (-v)) := by
  let w i := factor k (2*k) i (image D z)
  have hh := Bound.sum (range (2*k+1)) (fun i => w i • (V i-F (node D (2*k) i)))
    (fun i => ‖w i‖*a) (fun i hi => (he i (Nat.le_of_lt_succ (mem_range.mp hi))).smul _)
  simp only [smul_sub,sum_sub_distrib,← Finset.sum_mul] at hh
  have hu := (hh.mono (mul_le_mul_of_nonneg_right (Sampling.weight (image_small hD hz).le k) ha)).add
    (sample_error hD hz hk hv hp hf hs)
  unfold sample w at hu;rw [sub_add_sub_cancel] at hu;exact hu


end JointAreaLaws.Process
