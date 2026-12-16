import Gibbs.Locality.Twirl

/-!
# The two entry tests for independence of one qubit

Commuting with Z forces block diagonality. Commuting with X identifies
the two diagonal blocks, including all their off-diagonal entries.
-/
noncomputable section
open Matrix Finset
namespace Gibbs

variable {α : Type*} [DecidableEq α] {Λ : Finset α}

lemma agree_pair (x : Λ) (s t : Bits Λ)
    (h : AgreeOff {x.val} s t) (k : s x = t x) : s = t := by
  funext i
  by_cases p : i.val = x.val
  · exact (Subtype.ext p : i = x).symm ▸ k
  · exact h i (fun q => p (mem_singleton.mp q))

lemma onsite_z (x : Λ) : onsite Λ (x,2) =
    diagonal (fun s : Bits Λ => if s x then (-1 : ℂ) else 1) := by
  classical
  ext s t : 1
  show atSite x (pauli 2) s t = _
  rw [atSite_apply, diagonal_apply]
  by_cases p : s = t
  · subst t
    simp [AgreeOff, pauli]
  · rw [if_neg p]
    split
    · next h =>
      have a : s x ≠ t x := fun k => p (agree_pair x s t h k)
      simp [pauli, a]
    · rfl

def flipBit (x : Λ) (s : Bits Λ) : Bits Λ := Function.update s x (!s x)

@[simp] lemma flip_here (x : Λ) (s : Bits Λ) : flipBit x s x = (!s x) :=
  Function.update_self _ _ _

lemma flip_there {x i : Λ} (h : i.val ≠ x.val) (s : Bits Λ) : flipBit x s i = s i :=
  Function.update_of_ne (fun p => h (congrArg Subtype.val p)) _ _

@[simp] lemma flip_twice (x : Λ) (s : Bits Λ) : flipBit x (flipBit x s) = s := by
  simp [flipBit]

lemma flip_iff (x : Λ) (s t : Bits Λ) :
    t = flipBit x s ↔ AgreeOff {x.val} s t ∧ s x ≠ t x := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => (flip_there (by simpa using hi) s).symm, by simp⟩
  · rintro ⟨h,k⟩
    apply agree_pair x
    · intro i hi
      rw [flip_there (by simpa using hi), h _ hi]
    · rw [flip_here, Bool.eq_not_iff]
      exact Ne.symm k

lemma onsite_x (x : Λ) (s t : Bits Λ) :
    onsite Λ (x,0) s t = if t = flipBit x s then 1 else 0 := by
  classical
  show atSite x (pauli 0) s t = _
  simp only [atSite_apply, flip_iff]
  by_cases h : AgreeOff {x.val} s t <;> by_cases k : s x = t x <;> simp [pauli, h, k]

lemma onsite_x' (x : Λ) (s t : Bits Λ) :
    onsite Λ (x,0) s t = if s = flipBit x t then 1 else 0 := by
  rw [onsite_x]
  exact if_congr ⟨by rintro rfl; simp, by rintro rfl; simp⟩ rfl rfl

lemma CentralAt.flip {x : Λ} {A : Op (Bits Λ)} (h : CentralAt x A) (s t : Bits Λ) :
    A (flipBit x s) (flipBit x t) = A s t := by
  have a := congrFun (congrFun h.1.eq s) (flipBit x t)
  rw [Matrix.mul_apply, Matrix.mul_apply] at a
  simp only [onsite_x' x _ (flipBit x t), flip_twice, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, onsite_x x s, ite_mul, one_mul, zero_mul] at a
  exact a.symm

lemma CentralAt.zero {x : Λ} {A : Op (Bits Λ)} (h : CentralAt x A) (s t : Bits Λ)
    (e : s x ≠ t x) : A s t = 0 := by
  have a := h.2.eq
  rw [onsite_z] at a
  have b := congrArg (fun M : Op (Bits Λ) => M s t) a
  dsimp only at b
  rw [mul_diagonal, diagonal_mul] at b
  cases p : s x <;> cases q : t x <;> simp [p, q] at e b
  · exact neg_eq_self.mp b
  · exact neg_eq_self.mp b.symm

end Gibbs
