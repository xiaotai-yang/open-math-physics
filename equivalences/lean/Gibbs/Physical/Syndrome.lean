import Gibbs.Physical.Erase

/-! # A local repair removes precisely the defects in the patch -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}

variable {ξ : Site 2}

def isolated (G : Pt → Gate) (X : Region 2) (o : ℕ) (s : Bits Λ) :=
  (code G Λ).read s ∩ hood Λ X (budget*o) ⊆ X

lemma isolated.clean (h : isolated G X o s) (j : m ∈ X)
    (a : 0 < o) (v : foot c ⊆ Λ) (k : NearBy (center m) (radius o) c)
    (l : check G s c R ≠ 0) : socket c R ∈ X :=
  h (mem_inter.mpr ⟨fault_at.mpr ⟨v,l⟩,mem_hood.mpr
    ⟨v (socket_mem _ _),m,j,confines (socket_mem _ _) k (covers a)⟩⟩)

lemma annulus {s : Bits (cube ξ i)} (h : isolated G X o s) (j : m ∈ X)
    (a : 0 < o) (y : Small X o) :
    Dilation.Annulus G (crop ξ i) (field s) (center m) (o+2) (radius o) := by
  intro c l k b
  refine passes.mpr fun R => by_contra fun t => b ?_
  exact close (socket_mem c R) (y m j _ (h.clean j a (survives.mp l) k t))

lemma remove_one {s : Bits (cube ξ i)} (h : isolated G X o s) (j : m ∈ X)
    (a : 0 < o) (y : Small X o) (v : Fixed G (crop ξ i) s m o u) (l : foot c ⊆ cube ξ i) :
    check G (write X s u) c R ≠ 0 ↔ check G s c R ≠ 0 ∧ socket c R ∉ X := by
  by_cases q : NearBy (center m) (radius o) c
  · have b := Gate.ok_iff.mp (v.solve c (survives.mpr l) q) R
    rw [check,write_ports l,b]
    exact ⟨fun t => (t rfl).elim,fun k => (k.2 (h.clean j a l q k.1)).elim⟩
  have e : socket c R ∉ X := by
    intro t
    have k := close (socket_mem c R) (y m j _ t)
    have z := mul_le_mul_of_nonneg_right Dilation.factor_large
      (show 0 ≤ (o:ℤ)+2 by omega)
    exact q (k.more (by unfold radius;omega))
  rw [and_iff_left e,check,write_ports l,v.keep _ q]
  rfl

end Gibbs.Physical
