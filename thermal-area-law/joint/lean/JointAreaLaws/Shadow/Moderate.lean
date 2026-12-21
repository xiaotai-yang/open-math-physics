import JointAreaLaws.Code.Scalar
import JointAreaLaws.Rates.Binary

/-! Exponential bounds in the local budget. This budget stays fixed as the working precision varies. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {w v m n k p : I → ℕ} {x y z : I → ℝ}

def Moderate (w : I → ℕ) (x : I → ℝ) := ∃ k : I → ℕ, Small w k ∧ ∀ i,x i ≤ 2^(k i)

namespace Moderate
theorem mono (h : Moderate w y) (hx : ∀ i,x i ≤ y i) : Moderate w x :=
  let ⟨k,hk,he⟩ := h;⟨k,hk,fun i => (hx i).trans (he i)⟩

theorem pull (h : Moderate w x) (f : J → I) :
    Moderate (fun j => w (f j)) (fun j => x (f j)) :=
  let ⟨_,hk,he⟩ := h;⟨_,hk.reindex f,fun _ => he _⟩

theorem power (h : Small w k) : Moderate w (fun i => 2^(k i)) := ⟨_,h,fun _ => le_rfl⟩

theorem nat (h : Small w n) : Moderate w fun i => n i :=
  ⟨_,h,fun i => by dsimp only;exact_mod_cast (show n i ≤ 2^(n i) from Nat.lt_two_pow_self.le)⟩

theorem const (w : I → ℕ) (r : ℝ) : Moderate w fun _ => r :=
  (nat (Small.const w ⌈r⌉₊)).mono fun _ => Nat.le_ceil _

theorem limit (h : Moderate w x) : ∃ q : ℕ,∀ i,x i ≤ 2^((w i+2)^q) := by
  obtain ⟨k,⟨q,hq⟩,he⟩ := h
  exact ⟨q,fun i => (he i).trans (pow_le_pow_right₀ (by norm_num) (hq i))⟩

theorem of_parts {b : I → Prop} (h : Moderate (fun i : Subtype b => w i.val) (fun i => x i.val))
    (g : Moderate (fun i : {i // ¬b i} => w i.val) (fun i => x i.val)) :
    Moderate w x := by
  obtain ⟨a,ha⟩ := h.limit;obtain ⟨d,hd⟩ := g.limit
  refine ⟨_,Small.pow ((Small.bound w).add_right 2) (a+d),?_⟩
  intro i
  by_cases he : b i
  · exact (ha ⟨i,he⟩).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.pow_le_pow_right (by omega) (by omega)))
  exact (hd ⟨i,he⟩).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem add (h : Moderate w x) (g : Moderate w y) : Moderate w fun i => x i + y i := by
  obtain ⟨k,hk,he⟩ := h;obtain ⟨l,hl,hg⟩ := g
  refine ⟨_,(hk.add hl).add_right 1,fun i => ?_⟩
  rw [pow_succ,mul_two]
  exact add_le_add ((he i).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    ((hg i).trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem mul (h : Moderate w x) (g : Moderate w y) (hy : ∀ i,0 ≤ y i) :
    Moderate w fun i => x i*y i := by
  obtain ⟨k,hk,he⟩ := h;obtain ⟨l,hl,hg⟩ := g
  exact ⟨_,hk.add hl,fun i => by
    rw [pow_add];exact mul_le_mul (he i) (hg i) (hy i) (by positivity)⟩

theorem scale (h : Moderate w x) (c : ℝ) (hc : 0 ≤ c) :
    Moderate w fun i => c*x i := (h.mul (const _ c) (fun _ => hc)).mono fun _ => (mul_comm ..).le

theorem pow (h : Moderate w x) (hx : ∀ i,0 ≤ x i) (hn : Small w n) :
    Moderate w fun i => x i ^ (n i) := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨_,hk.mul hn,fun i => by rw [pow_mul];exact pow_le_pow_left₀ (hx i) (he i) _⟩

theorem exp (h : ∀ i,x i ≤ (n i:ℝ)) (hn : Small w n) :
    Moderate w fun i => Real.exp (x i) :=
  ⟨_,hn.scale 2,fun i => Rates.bit_lower (by push_cast;linarith [h i])⟩

theorem sum {X : I → Type} [∀ i,Fintype (X i)] (hn : Small w fun i => Fintype.card (X i))
    {F : ∀ i,X i → ℝ} (h : Moderate (fun j : Sigma X => w j.1) (fun j => F j.1 j.2)) :
    Moderate w fun i => ∑ j,F i j := by
  obtain ⟨a,ha⟩ := h.limit
  have hp := power (((Small.bound w).add_right 2).pow a)
  refine ((nat hn).mul hp (by intros;positivity)).mono fun i => ?_
  exact (sum_le_sum (fun j _ => ha ⟨i,j⟩)).trans_eq (by dsimp only;rw [sum_const,card_univ,nsmul_eq_mul])

end Moderate

/-- A uniform additive loss of polynomially many bits of accuracy. -/
def Loss (w p : I → ℕ) (x : I → ℝ) := Moderate w fun i => 2^(p i) * x i

namespace Loss

theorem mono (h : Loss w p y) (hx : ∀ i,x i ≤ y i) : Loss w p x :=
  Moderate.mono h fun _ => mul_le_mul_of_nonneg_left (hx _) (by positivity)
theorem pull (h : Loss w p x) (f : J → I) :
    Loss (fun j => w (f j)) (fun j => p (f j)) (fun j => x (f j)) :=
  Moderate.pull h f

theorem add (h : Loss w p x) (g : Loss w p y) : Loss w p fun i => x i + y i :=
  Moderate.mono (Moderate.add h g) fun _ => (mul_add ..).le

theorem mul (h : Loss w p x) (g : Moderate w y) (hy : ∀ i,0 ≤ y i) :
    Loss w p fun i => x i * y i :=
  Moderate.mono (Moderate.mul h g hy) fun _ => (mul_assoc ..).symm.le

theorem scale (h : Loss w p x) (c : ℝ) (hc : 0 ≤ c) :
    Loss w p fun i => c*x i := (h.mul (Moderate.const _ c) (fun _ => hc)).mono fun _ => (mul_comm ..).le

theorem zero (w p : I → ℕ) : Loss w p fun _ => 0 :=
  Moderate.mono (Moderate.const w 0) fun _ => by simp

theorem tiny (w p : I → ℕ) : Loss w p fun i => Rates.tiny (p i) :=
  Moderate.mono (Moderate.const w 1) fun _ => by dsimp only;rw [Rates.tiny,mul_inv_cancel₀ (by positivity)]

theorem decrease (h : Loss w p x) (hx : ∀ i,0 ≤ x i) (hn : ∀ i,n i ≤ p i) :
    Loss w n x :=
  Moderate.mono h fun i => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hn i)) (hx i)

theorem moderate (h : Loss w p x) (hx : ∀ i,0 ≤ x i) : Moderate w x :=
  Moderate.mono h fun i => le_mul_of_one_le_left (hx i) (one_le_pow₀ (by norm_num))

theorem sum {X : I → Type} [∀ i,Fintype (X i)] (hn : Small w fun i => Fintype.card (X i))
    {F : ∀ i,X i → ℝ}
    (h : Loss (fun j : Sigma X => w j.1) (fun j => p j.1) (fun j => F j.1 j.2)) :
    Loss w p fun i => ∑ j,F i j := by
  unfold Loss
  simp only [Finset.mul_sum]
  exact Moderate.sum hn h

end Loss


end JointAreaLaws.Shadow
