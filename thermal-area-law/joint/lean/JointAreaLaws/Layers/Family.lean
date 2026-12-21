import JointAreaLaws.Layers.Product

/-! Overlaying arbitrarily many independent layers under a pointwise occupancy bound. Only the number using a given site enters the final dimension and incident strength. -/
noncomputable section
namespace JointAreaLaws.Layers
open Real Finset Gibbs Matrix CkgGap Equiv Plane Cells Overlap
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {w : ℕ} {b c : ℝ}

def blank (w : ℕ) : Sheet w := ⟨1,fun _ => 0,fun _ => le_rfl⟩

def empty (w : ℕ) : System w 0 where
  plane := blank w
  H := ⟨zeroEnergy _,fun _ => 0,by simp,fun _ => isHermitian_zero,
    fun _ => Box.Supported.zero _,fun _ h => (h rfl).elim,fun _ => by simp⟩

variable {I : Type} [DecidableEq I] {d : ℕ}
    (P : I → System w b) (Z : Pixel w → Finset I)

def amount (S : Finset I) (z : Pixel w) := (Z z ∩ S).card

theorem amount_mem {i : I} {S : Finset I} (hi : i ∉ S) {z : Pixel w} (h : i ∈ Z z) :
    amount Z (insert i S) z = amount Z S z + 1 := by
  have he : Z z ∩ insert i S = insert i (Z z ∩ S) := by
    ext a;by_cases ha : a=i <;> simp [ha,h]
  rw [amount,he,card_insert_of_notMem (by simp [hi])];rfl

theorem amount_out {i : I} {z : Pixel w} (h : i ∉ Z z) (S : Finset I) :
    amount Z (insert i S) z = amount Z S z := by
  have he : Z z ∩ insert i S = Z z ∩ S := by
    ext a;by_cases ha : a=i <;> simp [ha,h]
  rw [amount,he];rfl

structure Builds (P : I → System w b) (Z : Pixel w → Finset I) (d : ℕ)
    (S : Finset I) (Q : System w c) : Prop where
  site : ∀ z,Q.size z ≤ d^amount Z S z
  norm : ∀ z,Q.load z ≤ amount Z S z*b
  bound : ∀ i ∈ S,∀ s r,1 ≤ r → (P i).info s r ≤ Q.info s r

theorem build (hd : ∀ i z,(P i).size z ≤ d)
    (hs : ∀ i z,i ∉ Z z → (P i).size z = 1) (S : Finset I) :
    ∃ c,∃ Q : System w c,Builds P Z d S Q := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,empty _,fun z => ?_,fun z => ?_,by simp⟩
    · simp only [amount,inter_empty,card_empty,pow_zero];exact le_rfl
    simpa [amount] using (empty w).load_le z
  | insert i S hi ih =>
    obtain ⟨c,Q,hQ⟩ := ih
    refine ⟨_,Q.stack (P i).thin,?_,?_,?_⟩
    · intro z
      rw [System.stack_size]
      by_cases hz : i ∈ Z z
      · rw [amount_mem Z hi hz,pow_succ];exact Nat.mul_le_mul (hQ.site z) (hd i z)
      rw [amount_out Z hz,show (P i).thin.size z = 1 from hs i z hz,mul_one]
      exact hQ.site z
    · intro z
      apply (Q.stack_load _ _).trans
      by_cases hz : i ∈ Z z
      · rw [amount_mem Z hi hz,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add (hQ.norm z) ((P i).thin.load_le z)
      rw [amount_out Z hz]
      have hv := (P i).load_thin z
      rw [if_pos (hs i z hz)] at hv
      exact (add_le_add (hQ.norm z) hv).trans_eq (add_zero _)
    intro k hk s r hr
    rw [System.stack_info]
    rcases mem_insert.mp hk with rfl|hk
    · exact le_add_of_nonneg_left (Q.info_nn _ hr)
    exact (hQ.bound k hk _ _ hr).trans (le_add_of_nonneg_right ((P i).thin.info_nn _ hr))

theorem assemble [Fintype I] (hb : 0 ≤ b) (h₁ : 1 ≤ d)
    (hd : ∀ i z,(P i).size z ≤ d)
    (hs : ∀ i z,i ∉ Z z → (P i).size z = 1) (hz : ∀ z,(Z z).card ≤ 2) :
    ∃ c,∃ Q : System w c,(∀ z,Q.size z ≤ d^2) ∧ (∀ z,Q.load z ≤ 2*b) ∧
      ∀ i s r,1 ≤ r → (P i).info s r ≤ Q.info s r := by
  obtain ⟨c,Q,h⟩ := build P Z hd hs univ
  have he (z) : amount Z univ z ≤ 2 := by simpa only [amount,inter_univ] using hz z
  exact ⟨c,Q,fun z => (h.site z).trans (Nat.pow_le_pow_right h₁ (he z)),
    fun z => (h.norm z).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he z) hb),
    fun i => h.bound i (mem_univ _)⟩


end JointAreaLaws.Layers
