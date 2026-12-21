import JointAreaLaws.Code.Matrix
import JointAreaLaws.Numeric.Quotient

/-! Implementing the actual Gaussian integer block multiplication on the four stacks. Matrix dimensions may vary across inputs. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Numeric
variable {I : Type} {C : Context I} {X : I → Type} [∀ i,Fintype (X i)]
    {e : ∀ i,Order (X i)} {P Q : ∀ i,Block (X i)} {p : I → ℕ}

abbrev BlockBits := ℤ × MatrixBits Digit

def pack {X : Type} [Fintype X] (e : Order X) (P : Block X) : BlockBits :=
  (P.power,rows e e P.digits)

def Packed (C : Context I) (e : ∀ i,Order (X i)) (P : ∀ i,Block (X i)) :=
  Calc C fun i => pack (e i) (P i)

theorem Calc.digitTimes {x y : I → Digit} (h : Calc C x) (g : Calc C y) :
    Calc C fun i => Digit.times (x i) (y i) :=
  ((h.fst.imul g.fst).isub (h.snd.imul g.snd)).pair
    ((h.fst.imul g.snd).iadd (h.snd.imul g.fst))

theorem Calc.height {x : I → Digit} (h : Calc C x) : Calc C fun i => Digit.height (x i) :=
  h.fst.abs.max h.snd.abs

theorem Calc.digitDrop {x : I → Digit} (h : Calc C x) (hp : Calc C p) (hs : Small C.r p) :
    Calc C fun i => Digit.drop (p i) (x i) := by
  have hu := (Calc.const C (2:ℤ)).ipow hp hs
  exact (h.fst.idiv hu).pair (h.snd.idiv hu)

namespace Packed

theorem power (h : Packed C e P) : Calc C fun i => (P i).power := Calc.fst h

theorem digits (h : Packed C e P) : Entries C e e fun i => (P i).digits := Calc.entries (Calc.snd h)

theorem extend {J : Type} {D : Context J} {f : J → I} (h : Packed C e P) (he : Extension C D f) :
    Packed D (fun j => e (f j)) (fun j => P (f j)) := he.lift h

theorem raw (h : Packed C e P) (g : Packed C e Q) (hw : Width C X) :
    Packed C e fun i => (P i).rawProduct (Q i) := by
  refine (h.power.iadd g.power).pair (hw.matrix hw e e (fun i => ((P i).rawProduct (Q i)).digits) ?_)
  intro J D f x y he hx hy
  apply (hw.pull he).sum (fun j => e (f j)) (fun j k => Digit.times
    ((P (f j)).digits (x j) k) ((Q (f j)).digits k (y j)))
  intro K E u k hu hk
  exact (h.digits _ _ (f ∘ u) (fun l => x (u l)) k (he.trans hu) (hu.lift hx) hk).digitTimes
    (g.digits _ _ (f ∘ u) k (fun l => y (u l)) (he.trans hu) hk (hu.lift hy))

theorem height (h : Packed C e P) (hw : Width C X) : Calc C fun i => (P i).height := by
  apply hw.maxMatrix hw e e (fun i => _root_.Matrix.of fun a b => Digit.height ((P i).digits a b))
  exact fun _ _ _ _ _ he hx hy => (h.digits _ _ _ _ _ he hx hy).height

theorem round (h : Packed C e P) (hw : Width C X) (hp : Calc C p) :
    Packed C e fun i => (P i).rounded (p i) := by
  have hu := h.height hw
  have hk := hu.log2.succ.sub hp
  have hs : Small C.r (fun i => Digit.shift (p i) (P i).height) := by
    refine (hu.size.nat.add_right 1).mono ?_
    intro i;unfold Digit.shift
    have he : ((P i).height).log2 ≤ ((P i).height).size := by
      by_cases hz : (P i).height = 0
      · rw [hz];exact le_rfl
      exact (Nat.lt_size.mpr (Nat.log2_self_le hz)).le
    omega
  refine (h.power.iadd hk.ofNat).pair (hw.matrix hw e e (fun i => ((P i).rounded (p i)).digits) ?_)
  intro J D f x y he hx hy
  exact (h.digits _ _ _ _ _ he hx hy).digitDrop (he.lift hk) (he.small hs)

theorem mul (h : Packed C e P) (g : Packed C e Q) (hw : Width C X) (hp : Calc C p) :
    Packed C e fun i => (P i).mul (Q i) (p i) :=
  (h.raw g hw).round hw hp

theorem sumDigit (h : Packed C e P) (hw : Width C X) : Calc C fun i => (P i).sumDigit := by
  apply hw.sum e (fun i j => (P i).digits j j)
  exact fun _ _ _ k he hk => h.digits _ _ _ k k he hk hk

theorem integer (h : Packed C e P) (hw : Width C X) : Calc C fun i => (P i).integer := by
  apply hw.sum e (fun i j => ((P i).digits j j).1)
  exact fun _ _ _ k he hk => (h.digits _ _ _ k k he hk hk).fst

end Packed


end JointAreaLaws.Code
