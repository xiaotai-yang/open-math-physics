import Gibbs.Geometry.Cubes
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-! # Four ports and binary linear checks -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2


@[simp] lemma double (a : 𝔹) : a+a = 0 := by
  simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel a

@[simp] lemma collapse (a b : 𝔹) : a+(a+b) = b := by rw [← add_assoc,double,zero_add]

lemma eq_of_double {a b : 𝔹} (e : a+b = 0) : a = b :=
  add_left_cancel (e.trans (double a).symm) |>.symm

/-- First bit selects the normal axis (false for horizontal).
Second bit selects the high end. -/
abbrev Dir := Bool × Bool
abbrev west : Dir := (false,false)
abbrev east : Dir := (false,true)
abbrev south : Dir := (true,false)
abbrev north : Dir := (true,true)
def opposite (p : Dir) : Dir := (p.1,!p.2)

@[simp] lemma back (p : Dir) : opposite (opposite p) = p := by simp [opposite]

abbrev Ports := Dir → 𝔹
abbrev Rule := Ports → 𝔹

/-- A dormant port is completely unconstrained. An active port can
be free as a single bit but must still carry a well-formed word. -/
structure Gate where
  live : Dir → Prop
  asks : Rule → Prop
  linear : ∀ f, asks f → ∀ u v, f (u+v) = f u + f v
  known : ∀ f, asks f → ∀ u v, (∀ p, live p → u p = v p) → f u = f v

variable {g : Gate} {p q : Dir} {u v : Ports}

def Gate.ok (g : Gate) (u : Ports) := ∀ f, g.asks f → f u = 0
def Gate.read (g : Gate) (u : Ports) (f : Rule) : 𝔹 := if g.asks f then f u else 0

lemma Gate.read_add (g : Gate) (u v : Ports) (f : Rule) :
    g.read (u+v) f = g.read u f + g.read v f := by
  unfold read
  split
  · exact g.linear _ ‹_› _ _
  · rw [add_zero]

@[simp] lemma Gate.read_zero (g : Gate) (f : Rule) : g.read 0 f = 0 := by
  simpa using g.read_add 0 0 f

lemma Gate.ok_iff : g.ok u ↔ ∀ f, g.read u f = 0 :=
  ⟨fun h f => by unfold read; split; exact h _ ‹_›; rfl,
   fun h f i => by simpa [read,i] using h f⟩

lemma Gate.blank (g : Gate) : g.ok 0 := ok_iff.mpr g.read_zero

lemma Gate.ok.change (a : g.ok u) (h : ∀ p, g.live p → u p = v p) : g.ok v :=
  fun f i => (g.known _ i _ _ h).symm.trans (a f i)

def build {ι : Type} (live : Dir → Prop) (f : ι → Rule)
    (a : ∀ i u v, f i (u+v) = f i u + f i v)
    (b : ∀ i u v, (∀ p, live p → u p = v p) → f i u = f i v) : Gate where
  live := live
  asks j := ∃ i, f i = j
  linear := by rintro _ ⟨i,rfl⟩; exact a i
  known := by rintro _ ⟨i,rfl⟩; exact b i

lemma build_ok {ι : Type} {live : Dir → Prop} {f : ι → Rule} {a b} :
    (build live f a b).ok u ↔ ∀ i, f i u = 0 :=
  ⟨fun h i => h _ ⟨i,rfl⟩,by rintro h _ ⟨i,rfl⟩; exact h i⟩


end Gibbs.Relay
