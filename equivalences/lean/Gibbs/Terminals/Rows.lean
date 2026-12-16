import Gibbs.Terminals.Channel

/-! # The two physical terminal regions and their separation -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
namespace Gibbs.Terminals
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}

def contact (k : ℕ) (b : Bool) (x : ℤ) := pin (rim (length k) (side b) x)
def band (k : ℕ) (b : Bool) : Region 2 := (Ico 0 (length k)).image (contact k b)
def ends (k : ℕ) := band k false ∪ band k true

lemma access (b : Bool) (l : 0 ≤ x) (r : x < length k) : contact k b x ∈ band k b :=
  mem_image.mpr ⟨_,mem_Ico.mpr ⟨l,r⟩,rfl⟩

lemma band_sub (k : ℕ) (b : Bool) : band k b ⊆ square k := by
  intro m i
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  have t := face_in (len_pos _) (mem_Ico.mp u).1 (mem_Ico.mp u).2 (side b)
  rw [contact,← to_face]
  exact bounded (in_grid.mpr t) (port_mem _ _)

lemma part (k : ℕ) (b : Bool) : band k b ⊆ ends k := by
  cases b
  · exact subset_union_left
  · exact subset_union_right
lemma ends_sub (k : ℕ) : ends k ⊆ square k := union_subset (band_sub ..) (band_sub ..)
lemma present (k : ℕ) (b : Bool) : (band k b).Nonempty := ⟨_,access b le_rfl (len_pos _)⟩

lemma heights (i : m ∈ band k b) : m 1 = if b then (width k:ℤ) else 0 := by
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  cases b <;> simp [contact,pin,rim,side,address,point,width_eq]

lemma contact_inj : Function.Injective (contact k b) :=
  fun _ _ h => congrArg (fun e : Edge => e.2.1) (pin_inj h)

lemma apart {r : ℕ} (a : r < width k) : Apart r (band k false) (band k true) := by
  intro x i y j u
  have v := u 1
  rw [heights i,heights j] at v
  simp only [Bool.false_eq_true,↓reduceIte] at v
  omega

lemma width_grows (k : ℕ) : k < width k := by
  have h := Dilation.growth k
  have e := mul_le_mul_of_nonneg_right (show 1 ≤ scale by have := at_least;omega)
    (len_pos k).le
  rw [one_mul,← width_eq] at e
  omega

end Gibbs.Terminals
