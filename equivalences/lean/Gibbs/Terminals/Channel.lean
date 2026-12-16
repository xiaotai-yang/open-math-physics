import Gibbs.Votes.Probability

/-! # Send the same logical bit to the north and south sides -/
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

def wire : Gate where
  live p := p.1 = true
  asks f := f = fun m => m south + m north
  linear := by rintro _ rfl v u;exact add_add_add_comm _ _ _ _
  known := by rintro _ rfl v u h;dsimp only;rw [h south rfl,h north rfl]

def plain : Style := fun _ => false
def side (b : Bool) : Dir := (true,b)
def circuit (k : ℕ) : Pt → Gate := board k plain wire
def model (k : ℕ) := code (circuit k) (square k)
def device (k : ℕ) (K : ℝ) := sample k plain wire K
def family (K : ℝ) := Physical.family plain wire K

lemma channel {m : Ports} : wire.ok m ↔ m south = m north := by
  constructor
  · intro h
    exact eq_of_double (h _ rfl)
  intro i
  rintro _ rfl
  dsimp only
  rw [i,double]

@[simp] lemma tag (p : Dir) : color plain p = p := by simp [color,plain]

lemma valid (s : Bits (square k)) (i : Rect 0 (length k) c)
    (j : Disjoint (faults c) ((model k).read s)) :
    (circuit k c).ok (ports (field s) c) := by
  apply Gate.ok_iff.mpr
  intro R
  by_contra m
  exact disjoint_left.mp j (mem_image.mpr ⟨R,(Circuit.listed _).property R,rfl⟩)
    (fault_at.mpr ⟨bounded (in_grid.mpr i),m⟩)

lemma ground (h : Good k plain wire Tiles.All f) (s : Bits (square k)) :
    (model k).read (write ∅ s f) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x j
  obtain ⟨c,R,rfl,d,b⟩ := fault.mp j
  rw [Physical.check,write_ports d] at b
  exact b (Gate.ok_iff.mp (h c (in_grid.mp (original (d.trans (inner _)))) trivial) R)

end Gibbs.Terminals
