import JointAreaLaws.Lower.Energy
import Mathlib.Algebra.BigOperators.Intervals

/-! From an arbitrary transposition to adjacent ones. We count path
length and congestion separately, without expanding the Hilbert space. -/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Finset Real Equiv
open scoped Matrix.Norms.L2Operator

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem bond_comm (i j : I) : bond C i j = bond C j i := by
  by_cases e : i = j
  · subst j; rfl
  rw [bond,bond,signed,signed,if_neg e,if_neg (Ne.symm e), Equiv.swap_comm]

theorem signed_unit (i j : I) : signed C i j ∈ unitary (Op (I → C)) := by
  have he : (signed C i j)ᴴ = signed C i j := by
    by_cases h : i = j <;> simp [signed,h]
  constructor <;> rw [star_eq_conjTranspose,he,signed_sq]

theorem signed_triangle (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    signed C i k = signed C i j * signed C j k * signed C i j := by
  simp only [signed,if_neg hij,if_neg hjk,if_neg hik,Matrix.neg_mul,Matrix.mul_neg,
    onSlots_mul]
  rw [swap_conjugate (Equiv.swap i j) j k,swap_apply_right,swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk),
    mul_assoc,Equiv.swap_mul_self,mul_one]
  exact (neg_neg _).symm

variable {X : Type} [Fintype X] [DecidableEq X]

def len (v : X → ℂ) := ‖WithLp.toLp 2 v‖

omit [DecidableEq X] in
theorem len_sq (v : X → ℂ) : len v ^2 = mass v := EuclideanSpace.norm_sq_eq _

theorem len_unit {U : Op X} (hu : U ∈ unitary (Op X)) (v : X → ℂ) :
    len (U *ᵥ v) = len v := by
  rw [← sq_eq_sq₀ (by unfold len; positivity) (by unfold len; positivity),
    len_sq,len_sq,← form_gram,show Uᴴ*U=1 from hu.1,form_one]

omit [DecidableEq X] in
theorem len_add (u v : X → ℂ) : len (u+v) ≤ len u + len v :=
  norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

def disp (v : X → ℂ) (U : Op X) := len ((1-U)*ᵥ v)

theorem disp_mul (v : X → ℂ) {U : Op X} (hu : U ∈ unitary (Op X)) (V : Op X) :
    disp v (U*V) ≤ disp v U + disp v V := by
  have e : 1-U*V = 1-U + U*(1-V) := by rw [Matrix.mul_sub,mul_one];abel
  rw [disp,e,add_mulVec,← mulVec_mulVec]
  exact (len_add _ _).trans_eq (by rw [len_unit hu]; rfl)

def gap (i j : I) (v : (I → C) → ℂ) := disp v (signed C i j)

theorem gap_sq (i j : I) (v : (I → C) → ℂ) :
    gap i j v ^ 2 = 2 * form (bond C i j) v := by rw [gap,disp,len_sq,bond_mass,bond]

theorem gap_nonneg (i j : I) (v : (I → C) → ℂ) : 0 ≤ gap i j v := norm_nonneg _

theorem gap_triangle (i j k : I) (v : (I → C) → ℂ)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    gap i k v ≤ 2 * gap i j v + gap j k v := by
  rw [gap,signed_triangle i j k hij hjk hik]
  apply (disp_mul v (mul_mem (signed_unit _ _) (signed_unit _ _)) _).trans
  apply (add_le_add (disp_mul v (signed_unit _ _) _) le_rfl).trans_eq
  unfold gap
  ring

variable {N : ℕ}
abbrev Register (N : ℕ) (C : Type) := Fin N → C

def nextBond (N : ℕ) (C : Type) [DecidableEq C] (a : ℕ) : Op (Register N C) :=
  if h : a+1 < N then bond C ⟨a,by omega⟩ ⟨a+1,h⟩ else 0

def chainCost (v : Register N C → ℂ) (a : ℕ) :=
  √(2*form (nextBond N C a) v)

theorem next_nonneg (v : Register N C → ℂ) (a : ℕ) :
    0 ≤ form (nextBond N C a) v := by
  unfold nextBond
  split
  · exact bond_nonneg _ _ _
  · simp

theorem chain_step (v : Register N C → ℂ) (i j : Fin N) (h : i.val ≤ j.val) :
    gap i j v ≤ 2 * ∑ k ∈ Ico i.val j.val, chainCost v k := by
  induction e : j.val - i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hi : i = j
    · subst j; simp [gap,disp,signed,len]
    let a : Fin N := ⟨i.val+1,by omega⟩
    have h₁ : i.val < j.val := by omega
    have h₂ : chainCost v i.val = gap i a v := by
      rw [chainCost,nextBond,dif_pos (by omega),← gap_sq,sqrt_sq (gap_nonneg _ _ _)]
    rw [sum_eq_sum_Ico_succ_bot h₁,h₂]
    by_cases ha : a = j
    · rw [← ha]
      have he : Ico (i.val+1) a.val = ∅ := Ico_self _
      rw [he,sum_empty,add_zero]
      linarith [gap_nonneg i a v]
    have he : a.val = i.val + 1 := rfl
    have hg := gap_triangle i a j v (by omega) ha hi
    have ht := ih (j.val-a.val) (by omega) a (by omega) rfl
    rw [he] at ht
    linarith

def segment (a m : ℕ) : Finset (Fin N) :=
  univ.filter fun i => a ≤ i.val ∧ i.val < a+m

theorem mem_segment {a m : ℕ} {i : Fin N} :
    i ∈ segment a m ↔ a ≤ i.val ∧ i.val < a+m := by simp [segment]

theorem segment_card {a m : ℕ} (h : a+m ≤ N) : (segment (N := N) a m).card = m := by
  have he : (segment (N := N) a m).image Fin.val = Ico a (a+m) := by
    ext i
    rw [mem_image,mem_Ico]
    constructor
    · rintro ⟨j,hj,rfl⟩; exact mem_segment.mp hj
    · intro hi; exact ⟨⟨i,by omega⟩,mem_segment.mpr hi,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,Nat.card_Ico]
  omega

def pathEnergy (N : ℕ) (C : Type) [DecidableEq C] (a m : ℕ) : Op (Register N C) :=
  ∑ i ∈ Ico a (a+m), nextBond N C i

theorem path_nonneg (v : Register N C → ℂ) (a m : ℕ) :
    0 ≤ form (pathEnergy N C a m) v := by
  rw [pathEnergy,form_sum]
  exact sum_nonneg fun i _ => next_nonneg v i

theorem bond_compare (v : Register N C → ℂ) {a m : ℕ} (i j : Fin N)
    (hi : i ∈ segment a m) (hj : j ∈ segment a m) :
    form (bond C i j) v ≤ 4*m*form (pathEnergy N C a m) v := by
  wlog h : i.val ≤ j.val generalizing i j
  · rw [bond_comm]; exact this j i hj hi (by omega)
  have hs : Ico i.val j.val ⊆ Ico a (a+m) := by
    rw [mem_segment] at hi hj
    intro k hk; rw [mem_Ico] at hk ⊢; omega
  have he := (chain_step v i j h).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sqrt_nonneg _) (by norm_num))
  have ht := pow_le_pow_left₀ (gap_nonneg _ _ _) he 2
  rw [gap_sq,mul_pow] at ht
  have hsq (k : ℕ) : chainCost v k ^ 2 = 2 * form (nextBond N C k) v :=
    sq_sqrt (mul_nonneg (by norm_num) (next_nonneg _ _))
  have hcs := sum_mul_sq_le_sq_mul_sq (Ico a (a+m)) (fun _ => (1:ℝ)) (chainCost v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul, mul_one,Nat.card_Ico,Nat.add_sub_cancel_left,
    hsq,← Finset.mul_sum] at hcs
  rw [pathEnergy,form_sum]
  linarith

theorem complete_compare (v : Register N C → ℂ) {a m : ℕ} (h : a+m ≤ N) :
    form (complete C (segment a m)) v ≤ 4*(m:ℝ)^3*form (pathEnergy N C a m) v := by
  rw [complete,form_sum]
  simp only [form_sum]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => bond_compare v i j hi hj).trans_eq ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,segment_card h]
  ring

theorem defects_path (v : Register N C → ℂ) (hn : 0 < N) :
    defectEnergy v ≤ mass v + 4*(N:ℝ)^2*form (pathEnergy N C 0 N) v := by
  have h := complete_compare v (show 0+N ≤ N by omega)
  rw [show segment (N := N) 0 N = univ by ext i; simp [mem_segment]] at h
  have ht := (complete_defects v).trans h
  rw [Fintype.card_fin] at ht
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<N)
  linarith

end JointAreaLaws.Lower
