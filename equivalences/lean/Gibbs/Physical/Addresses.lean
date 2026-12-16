import Gibbs.Physical.Scale

/-! # Distinct labels for the equations and shared spins for the edges -/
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

def socket (c : Pt) (R : Rule) : Site 2 := address (tile scale c (index R,1))
def pin (e : Edge) : Site 2 :=
  address (point e.1 (scale*e.2.2) (scale*e.2.1+1))

lemma inset (R : Rule) : Rect 0 scale (index R,1) := by
  have := limits R
  have := at_least
  unfold Rect;dsimp;omega

lemma socket_inj {S : Rule} (h : socket c R = socket d S) : c = d ∧ R = S := by
  have e := address_inj h
  have u := congrArg (block scale) e
  have t := congrArg (spot scale) e
  change block scale (tile scale c (index R,1)) = block scale (tile scale d (index S,1)) at u
  change spot scale (tile scale c (index R,1)) = spot scale (tile scale d (index S,1)) at t
  rw [home _ (inset _),home _ (inset _)] at u
  rw [local_at _ (inset _),local_at _ (inset _)] at t
  exact ⟨u,layout.unique (congrArg Prod.fst t)⟩

lemma pin_low (e : Edge) : pin e (axis e.1) = scale*e.2.2 := by
  rw [pin,read_address,first]
lemma pin_high (e : Edge) : pin e (axis (!e.1)) = scale*e.2.1+1 := by
  rw [pin,read_address,ortho]

lemma pin_inj : Function.Injective pin := by
  rintro ⟨a,t,x⟩ ⟨b,y,z⟩ i
  have k : a = b := by
    rcases Bool.eq_or_eq_not a b with rfl|rfl
    · rfl
    have h := congrFun i (axis (!b))
    have u : scale*x = scale*y+1 :=
      (pin_low _).symm.trans (h.trans (pin_high _))
    have d := congrArg (·%scale) u
    dsimp only at d
    rw [full_rem,reduce (L := scale) y 1 (by decide) (by have := at_least;omega)] at d
    contradiction
  subst b
  have u : scale*x = scale*z := (pin_low _).symm.trans ((congrFun i _).trans (pin_low _))
  have v : scale*t+1 = scale*y+1 := (pin_high _).symm.trans ((congrFun i _).trans (pin_high _))
  rw [mul_left_cancel₀ positive.ne' u,mul_left_cancel₀ positive.ne' (add_right_cancel v)]

end Gibbs.Physical
