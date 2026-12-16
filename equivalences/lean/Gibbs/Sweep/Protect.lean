import Gibbs.Sweep.Errors
import Gibbs.Screen.Conclusion

/-! # Turning coverage of neighborhoods into protection of all ordinary crossings -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
variable {f : Site 2 → ℝ} {τ : ℝ}
def edges (Λ S W U : Region 2) (R : ℕ) := (W \ S) ∪ fringe Λ W U R

def except (Λ S W U D : Region 2) (R : ℕ) (f : Site 2 → ℝ) (δ : ℝ) :=
  fringe Λ W U R ∪ (faults S W f δ ∪ D)

lemma Selected.protect (k : Selected ρ ν f S W U R r w B θ η)
    (s : S = hood Λ I t) (q : W = hood Λ I (t+width R)) (p : R ≤ w)
    {l : List (Region 2)} (o : Tiling.Covers U (candidates S W U f δ \ D) (3*w) l) :
    Screen.Protects Λ U (except Λ S W U D R f δ) R ρ ν l η := by
  subst S W
  intro x x' y y' v e h
  have a := notMem_union.mp h
  obtain ⟨i,m⟩ := touches x' y' v e k.outer a.1
  have b := notMem_union.mp a.2
  have g : f x ≤ δ := le_of_not_gt fun t => b.1 (mem_filter.mpr ⟨i,t⟩)
  obtain ⟨P,l',u⟩ := o x (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨i,x'⟩,g⟩,b.2⟩)
  exact ⟨P,l',patch U R x,patch U (3*w) x,Subset.refl _,hood_mono (by omega),u,k.localLoss x x' m⟩

lemma card_add (S T : Region 2) :
    ((S ∪ T).card:ℝ) ≤ (S.card:ℝ)+T.card := by exact_mod_cast card_union_le S T

lemma Selected.edges_size (k : Selected ρ ν f S W U R r w B θ η)
    (e : ((Sweep.fringe Λ W U R).card:ℝ) ≤ τ*r) (t : τ ≤ 1) :
    ((edges Λ S W U R).card:ℝ) ≤ (4*B+1)*r :=
  (card_add _ _).trans (by linarith only [k.size,e,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) r)])

lemma except_size (e : ((Sweep.fringe Λ W U R).card:ℝ) ≤ τ*r)
    (s : ((faults S W f δ).card:ℝ) ≤ τ*r)
    (m : (D.card:ℝ) ≤ τ*r) :
    ((except Λ S W U D R f δ).card:ℝ) ≤ 3*τ*r :=
  (card_add _ _).trans ((add_le_add e ((card_add _ _).trans
    (add_le_add s m))).trans_eq (by ring))

end Gibbs.Sweep
