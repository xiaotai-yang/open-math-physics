import Gibbs.Dilation.Uniform
import Gibbs.Parity.Code

/-! # Embed a fixed number of binary equations per cell into a qubit lattice -/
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

/-- The stride is fixed independently of the recursion depth. -/
structure Layout where
  stride : ℕ
  wide : 3 ≤ stride
  index : Rule → ℤ
  unique : Function.Injective index
  bounds : ∀ R, 1 ≤ index R ∧ index R < stride

theorem layout_exists : Nonempty Layout := by
  let u := Fintype.equivFin Rule
  refine ⟨⟨Fintype.card Rule+3,by omega,fun R => (u R).val+1,?_,?_⟩⟩
  · intro R S h
    apply u.injective
    apply Fin.ext
    dsimp only at h
    omega
  · intro R
    have := (u R).isLt
    dsimp only
    omega

def layout : Layout := layout_exists.some
def stride : ℕ := layout.stride
def scale : ℤ := stride
def index : Rule → ℤ := layout.index

lemma at_least : 3 ≤ scale := Int.ofNat_le.mpr layout.wide
lemma positive : 0 < scale := by have := at_least;omega
lemma limits (R : Rule) : 1 ≤ index R ∧ index R < scale := layout.bounds R

def axis (b : Bool) : Fin 2 := if b then 1 else 0
def address (z : Pt) : Site 2 := fun i => if i = 0 then z.1 else z.2
def location (m : Site 2) : Pt := (m 0,m 1)

lemma axis_all (i : Fin 2) : ∃ b, axis b = i := by
  fin_cases i
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

@[simp] lemma read_address (z : Pt) (a : Bool) : address z (axis a) = atAxis z a := by
  cases a <;> rfl
@[simp] lemma at_location (m : Site 2) (a : Bool) : atAxis (location m) a = m (axis a) := by
  cases a <;> rfl
@[simp] lemma inverse (z : Pt) : location (address z) = z := rfl
@[simp] lemma inverse' (m : Site 2) : address (location m) = m := by
  funext i;obtain ⟨a,rfl⟩ := axis_all i;rw [read_address,at_location]

lemma address_inj : Function.Injective address :=
  fun _ _ h => congrArg location h

end Gibbs.Physical
