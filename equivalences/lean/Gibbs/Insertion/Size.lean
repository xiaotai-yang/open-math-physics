import Gibbs.Conditioning.Exterior

/-! # A support weight defined by volumes at larger radii -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}

def ratio (Λ X : Region d) (s : ℕ) := ((hood Λ X s).card:ℝ) / vol d s

lemma ratio_bound (Λ X : Region d) (s : ℕ) : ratio Λ X s ≤ X.card :=
  (div_le_iff₀ (vol_pos d s)).mpr (vol_hood _ _ _)

lemma bounded (Λ X : Region d) (s : ℕ) :
    BddAbove (Set.range (fun n : ℕ => ratio Λ X (s+n))) := by
  refine ⟨(X.card : ℝ),?_⟩
  rintro _ ⟨n,rfl⟩
  exact ratio_bound _ _ _

def size (Λ X : Region d) (s : ℕ) := 1 + ⨆ n : ℕ, ratio Λ X (s+n)

lemma size_bound (p : ∀ r ≥ s, ((hood Λ X r).card:ℝ) ≤ a*vol d r) :
    size Λ X s ≤ 1 + a := by
  apply add_le_add le_rfl
  exact ciSup_le fun n => (div_le_iff₀ (vol_pos _ _)).mpr (p _ (Nat.le_add_right _ _))

lemma vol_cost (Λ X : Region d) (s : ℕ) (p : s ≤ r) :
    ((hood Λ X r).card:ℝ) ≤ (size Λ X s-1)*vol d r := by
  apply (div_le_iff₀ (vol_pos _ _)).mp
  rw [size,add_sub_cancel_left]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le p
  exact le_ciSup (bounded Λ X s) n

lemma size_one (Λ X : Region d) (s : ℕ) : 1 ≤ size Λ X s := by
  have p := vol_cost Λ X s le_rfl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans p) (vol_pos _ _))

lemma size_pos (Λ X : Region d) (s : ℕ) : 0 < size Λ X s :=
  zero_lt_one.trans_le (size_one _ _ _)

lemma card_cost (i : X ⊆ Λ) (s : ℕ) : (X.card : ℝ) ≤ size Λ X s*vol d s :=
  (Nat.cast_le.mpr (card_le_card (sub_hood i))).trans
    ((vol_cost Λ X s le_rfl).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (vol_pos _ _).le))

end Gibbs.Insertion

