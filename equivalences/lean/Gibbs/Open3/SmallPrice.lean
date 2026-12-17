import Gibbs.Open3.ProfileBound
import Gibbs.Open3.Characters

/-! # Allowed small defects and their prices -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}
open scoped symmDiff

lemma no_parts {α : Type} [DecidableEq α] (H : Graph α) :
    parts H ∅ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S i
  obtain ⟨x,j⟩ := (mem_parts.mp i).2.2.1
  exact notMem_empty x ((mem_parts.mp i).1 j)

abbrev pieces (R : ℕ) (F : Region d) := parts (grid id R) F
def baseBits (Z : Code Λ) (R c : ℕ) (F : Region d) := shift Z c (pieces R F)

lemma Light.read (h : Light Z (grid id R) c n F) :
    Z.read (baseBits Z R c F) = F :=
  (shift_read (fun _ i => (h _ i).2) (packed _ _)).trans (flat_parts _ _)

lemma base_join (h : Remote (grid id R) F G) (Z : Code Λ) (c : ℕ) :
    baseBits Z R c (F ∪ G) = combine (baseBits Z R c F) (baseBits Z R c G) := by
  simp only [baseBits,pieces,remote_parts h]
  apply shift_join
  refine disjoint_left.mpr fun A i j => ?_
  obtain ⟨x,v⟩ := (mem_parts.mp i).2.2.1
  exact disjoint_left.mp h.disjoint ((mem_parts.mp i).1 v) ((mem_parts.mp j).1 v)

lemma Light.avoid (h : Light Z (grid id R) c n F) (i : F ⊆ A)
    (r : c ≤ L) (v : Avoids id R L A X) :
    Match X (baseBits Z R c F) (Parity.zeros Λ) := by
  apply Lives.avoid (X := Λ \ X) _ (disjoint_left.mpr (fun _ i j => (mem_sdiff.mp i).2 j))
  refine shift_lives (fun _ j => (h _ j).2) ?_
  intro C j x e
  obtain ⟨a,y,l,k⟩ := mem_hood.mp e
  have b := mem_parts.mp j
  exact mem_sdiff.mpr ⟨a,fun u => v.near b.2.2 (b.1.trans i) l u
    (k.symm.mono (Nat.mul_le_mul_right _ r))⟩

/-- D lists allowed check sites. It may exclude the side line as well
as a neighborhood of one fixed large background. -/
def fee (Z : Code Λ) (R c n : ℕ) (D : Region d) (p : Site d → ℂ) (F : Region d) :=
  if F ⊆ D ∧ Light Z (grid id R) c n F then ∏ x ∈ F, p x else 0

def signedFee (Z : Code Λ) (R c n : ℕ) (D P : Region d) (p : Site d → ℂ) (F : Region d) :=
  fee Z R c n D p F * character P (baseBits Z R c F)

variable {p : Site d → ℂ} {q : ℝ}

lemma fee_open (u : fee Z R c n D p F ≠ 0) :
    F ⊆ D ∧ Light Z (grid id R) c n F := by
  by_contra i
  exact u (if_neg i)

lemma fee_empty : fee Z R c n D p ∅ = 1 := by
  simp [fee,Light,Every,no_parts]

lemma fee_split (r : Remote (grid id R) F G) :
    fee Z R c n D p (F ∪ G) = fee Z R c n D p F * fee Z R c n D p G := by
  have h : (F ∪ G ⊆ D ∧ Light Z (grid id R) c n (F ∪ G)) ↔
      (F ⊆ D ∧ Light Z (grid id R) c n F) ∧ (G ⊆ D ∧ Light Z (grid id R) c n G) := by
    rw [union_subset_iff,light_union r,and_and_and_comm]
  simp only [fee,h,prod_union r.disjoint]
  split_ifs <;> simp_all only [zero_mul,mul_zero,and_self,not_true_eq_false,
    false_and,and_false]

lemma signed_empty : signedFee Z R c n D P p ∅ = 1 := by
  rw [signedFee,fee_empty,baseBits,pieces,no_parts,shift_empty,char_zero,one_mul]

lemma signed_split (r : Remote (grid id R) F G) :
    signedFee Z R c n D P p (F ∪ G) =
    signedFee Z R c n D P p F * signedFee Z R c n D P p G := by
  rw [signedFee,fee_split r,base_join r,char_add,mul_mul_mul_comm];rfl

lemma sign_norm (x : Interval.LineValue) : ‖sign x‖ = 1 := by
  have h : ‖(1 : ℂ)‖ = 1 := by simp
  unfold sign
  split
  · exact h
  rw [norm_neg,h]

lemma phase_norm (s : Bits Λ) (x : Site d) : ‖phase s x‖ = 1 := sign_norm _
lemma char_norm (P : Region d) (s : Bits Λ) : ‖character P s‖ = 1 :=
  Tube.norm_word _ _ (fun _ _ => phase_norm _ _)

lemma fee_norm (a : 0 ≤ q) (h : ∀ x ∈ D, ‖p x‖ ≤ q) :
    ‖fee Z R c n D p F‖ ≤ q ^ F.card := by
  rw [fee]
  split
  next j =>
    rw [Complex.norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun _ i => h _ (j.1 i))
  rw [norm_zero]
  exact pow_nonneg a _

lemma signed_norm : ‖signedFee Z R c n D P p F‖ = ‖fee Z R c n D p F‖ := by
  rw [signedFee,Complex.norm_mul,char_norm,mul_one]

end Gibbs.Open3
