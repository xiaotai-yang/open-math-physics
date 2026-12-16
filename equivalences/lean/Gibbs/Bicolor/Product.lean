import Gibbs.Bicolor.Probe

/-! # Factoring joint measurements at a separated cut -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}

structure Spread (Λ : Region d) (k R : ℕ) (F : Region d → Op (Bits Λ)) : Prop where
  local_op : ∀ A ⊆ Λ, Supported (hood Λ A k) (F A)
  factors : Factors (space d R) Λ F

lemma product {P Q : Op (Bits Λ)} (u : X ⊆ Λ) (v : Y ⊆ Λ)
    (d : Disjoint X Y) (a : Supported X P) (b : Supported Y Q)
    (h : Supported X H) (j : Supported Y J) :
    (P*Q)ᴴ * (H*J) * (P*Q) = Pᴴ * H * P * (Qᴴ * J * Q) := by
  have l := b.adj.apart a.adj v u d.symm
  have m := b.adj.apart h v u d.symm
  have n := (b.adj.mul j).apart a v u d.symm
  rw [conjTranspose_mul,l.eq,m.mul_mul_mul_comm,n.mul_mul_mul_comm,← Matrix.mul_assoc]

lemma Spread.probes (w : Spread Λ k R F)
    (s : SplitAt Z k R L X Y) (l : k+k ≤ R) (r : R ≤ L)
    (i : U ⊆ flagset Z) (j : V ⊆ flagset Z) (m : Separated loc R L U V)
    (a : X ⊆ Λ) (b : Y ⊆ Λ) (h : Apart R X Y) (q : Avoids loc R L V X)
    (z : Avoids loc R L U Y) (p : ℝ) (f : Supported X H) (t : Supported Y J) :
    read Z p F (H*J) (U ∪ V) = read Z p F H U * read Z p F J V := by
  have i' := (split_sub i).2
  have j' := (split_sub j).2
  have u := (w.local_op _ i').weaken (window_mask U Λ X k)
  have v := (w.local_op _ j').weaken (window_mask V Λ Y k)
  have d := separate_windows (Λ := Λ) l h (far m r) (miss q r) (miss z r)
  have h' : Supported (window Λ (cell U) X k) H := f.weaken subset_union_right
  have t' : Supported (window Λ (cell V) Y k) J := t.weaken subset_union_right
  refine product_weight s l r i j m a b h q z p
    ((u.adj.mul h').mul u) ((v.adj.mul t').mul v) ?_
  simp only [probe,mask,pick_join]
  rw [w.factors _ i' _ j' (mask_far m r le_rfl)]
  exact product (window_sub a) (window_sub b) d u v h' t'

lemma Spread.mass_split (w : Spread Λ k R F) (s : Strong Z k R L)
    (l : k+k ≤ R) (r : R ≤ L) (p : ℝ) :
    Splits loc R L (flagset Z) (mass Z p F) := by
  intro U i V j m
  have a := s _ (empty_subset _) _ (empty_subset _) (by simp [Apart])
  have e := w.probes a l r i j m (empty_subset _) (empty_subset _) (by simp [Apart])
    (absent _ _ _) (absent _ _ _) p (Supported.one _) (Supported.one _)
  rw [one_mul] at e
  rw [mass,mass,mass,e,norm_mul]


end Gibbs.Bicolor
