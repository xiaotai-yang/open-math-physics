import Gibbs.Physical.Distance

/-! # Read and prescribe the edge spins, keeping all unused qubits outside the patch -/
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

def value (a : Bool) : 𝔹 := if a then 1 else 0
def boolean (x : 𝔹) : Bool := decide (x ≠ 0)
lemma value_boolean (x : 𝔹) : value (boolean x) = x := by revert x;decide
lemma boolean_value (a : Bool) : boolean (value a) = a := by cases a <;> decide

def field (s : Bits Λ) : Canvas := fun e => if h : pin e ∈ Λ then value (s ⟨_,h⟩) else 0

lemma field_at (s : Bits Λ) (i : pin e ∈ Λ) : field s e = value (s ⟨_,i⟩) := dif_pos i
lemma value_xor (a b : Bool) : value (a ^^ b) = value a + value b := by
  cases a <;> cases b <;> decide

lemma port_add (s v : Bits Λ) (c : Pt) :
    ports (field (s ⊻ v)) c = ports (field s) c + ports (field v) c := by
  funext p
  simp only [ports,field,at_add,value_xor,Pi.add_apply]
  split <;> simp

lemma look (h : foot c ⊆ Λ) (s : Bits Λ) :
    ports (field (selectBits h s)) c = ports (field s) c := by
  funext p
  rw [ports,ports,field_at _ (port_mem _ _),field_at _ (h (port_mem _ _))]
  rfl

def write (X : Region 2) (s : Bits Λ) (f : Canvas) : Bits Λ := fun x =>
  if i : ∃ e, pin e = x.val then boolean (f i.choose) else if x.val ∈ X then false else s x

lemma write_at (X : Region 2) (s : Bits Λ) (f : Canvas) (h : pin e ∈ Λ) :
    write X s f ⟨pin e,h⟩ = boolean (f e) := by
  let i : ∃ d, pin d = pin e := ⟨e,rfl⟩
  rw [write,dif_pos i,pin_inj i.choose_spec]

lemma write_ports (h : foot c ⊆ Λ) (X : Region 2) (s : Bits Λ) (f : Canvas) :
    ports (field (write X s f)) c = ports f c := by
  funext p
  rw [ports,ports,field_at _ (h (port_mem c p)),write_at,value_boolean]

lemma write_exact (h : pin e ∈ Λ) (X : Region 2) (s : Bits Λ) (f : Canvas) :
    field (write X s f) e = f e := by rw [field_at _ h,write_at,value_boolean]

lemma incident (e : Edge) : ∃ c p, tap c p = e :=
  ⟨_,_,Seams.back_tap e false⟩

end Gibbs.Physical
