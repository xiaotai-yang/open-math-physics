import Magnets.AxisOrder.Positive

/-! # Diagonal projection onto a specified family of disagreements -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

def pt (Λ : Region d) [Nonempty Λ] (x : Site d) : Λ :=
  if h : x ∈ Λ then ⟨x,h⟩ else Classical.arbitrary Λ

lemma pt_mem (h : x ∈ Λ) : pt Λ x = ⟨x,h⟩ := dif_pos h
lemma pt_val (h : x ∈ Λ) : (pt Λ x).val = x := congrArg Subtype.val (pt_mem h)

def spin (s : Bits Λ) : Site d → Bool := fun x => s (pt Λ x)
def Walls (I : Finset (Edge d)) (s : Bits Λ) : Prop :=
  ∀ e ∈ I, spin s e.1 ≠ spin s e.2

instance (I : Finset (Edge d)) (s : Bits Λ) : Decidable (Walls I s) := by
  unfold Walls; infer_instance

def mask (Λ : Region d) [Nonempty Λ] (I : Finset (Edge d)) : Op (Bits Λ) :=
  diagonal fun s => if Walls I s then 1 else 0

def pin (Λ : Region d) [Nonempty Λ] (e : Edge d) := bond (pt Λ e.1) (pt Λ e.2)

lemma mask_le (Λ : Region d) [Nonempty Λ] (I : Finset (Edge d)) :
    Pos (1 - mask Λ I) := by
  rw [mask,← diagonal_one,diagonal_sub]
  intro s t
  rw [diagonal_apply]
  split_ifs <;> simp

lemma mask_mono (Λ : Region d) [Nonempty Λ] (h : I ⊆ E) :
    Pos (mask Λ I - mask Λ E) := by
  rw [mask,mask,diagonal_sub]
  intro s t
  have a : Walls E s → Walls I s := fun k e b => k e (h b)
  rw [diagonal_apply]
  split_ifs <;> simp
  grind

lemma mask_Z (I : Finset (Edge d)) (i : Λ) : Commute (mask Λ I) (Z i) := by
  rw [Z,onsite_z,mask]
  unfold Commute SemiconjBy
  rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1; funext;exact mul_comm _ _

lemma mask_pin (Λ : Region d) [Nonempty Λ] (I : Finset (Edge d)) (e : Edge d) :
    Commute (mask Λ I) (pin Λ e) :=
  (Commute.one_right _).add_right ((mask_Z I _).mul_right (mask_Z I _))

lemma mask_kill (Λ : Region d) [Nonempty Λ] (m : e ∈ I) : mask Λ I * pin Λ e = 0 := by
  rw [mask,pin,bond,Z,Z,onsite_z,onsite_z,diagonal_mul_diagonal,
    ←diagonal_one,diagonal_add,diagonal_mul_diagonal]
  ext s t : 1
  rw [diagonal_apply,Matrix.zero_apply]
  by_cases r : Walls I s
  · have k := r _ m
    unfold spin at k
    cases a : s (pt Λ e.1) <;> cases b : s (pt Λ e.2) <;> simp [r,a,b] at k ⊢
  simp [r]

lemma mask_X (h : Internal Λ I) (u : ∀ e ∈ I, i.val ∉ ends e) :
    Commute (mask Λ I) (X i) := by
  have a (s : Bits Λ) (e) (m : e ∈ I) (x) (j : x ∈ ends e) :
      spin (flipBit i s) x = spin s x :=
    flip_there (by rw [pt_val (h e m j)]; exact fun k => u e m (k ▸ j)) _
  have y (s : Bits Λ) : Walls I (flipBit i s) ↔ Walls I s := by
    unfold Walls
    refine forall_congr' fun e => forall_congr' fun m => ?_
    rw [a s e m _ (left_in _),a s e m _ (right_in _)]
  unfold Commute SemiconjBy
  ext s t : 1
  rw [mask,X,diagonal_mul,mul_diagonal,onsite_x]
  by_cases k : t = flipBit i s
  · subst t;simp [y]
  simp [k]

end AxisOrder
end Magnets
