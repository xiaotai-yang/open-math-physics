import JointAreaLaws.Code.Division

/-! Counted loops with binary indices. Exponentiation is charged against the value of the exponent and the bit length of the base. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A : Type} [Format A] {C : Context I} {n : I → ℕ}

theorem Sized.bounded {r : I → ℕ} {S : I → ℕ → ℕ} {x : I → ℕ}
    (h : Size r x) (hs : ∀ i k,k ≤ n i → S i k ≤ x i) : Sized r n S :=
  (h.reindex owner).below fun j => hs _ _ j.property

theorem Sized.all {r : I → ℕ} {S : I → ℕ → A}
    (h : ∀ (J : Type) (f : J → I) (k : J → ℕ), (∀ j,k j ≤ n (f j)) →
      Size (fun j => r (f j)) fun j => S (f j) (k j)) : Sized r n S :=
  h _ owner turn (fun j => j.property)

theorem count_bounded (hn : Small C.r n) : Sized C.r n (fun _ i => i) :=
  Sized.bounded hn.encoded fun _ _ h => h

namespace Calc

theorem counted (hn : Calc C n) (hs : Small C.r n) (S : I → ℕ → A)
    (h0 : Calc C (fun i => S i 0)) (hb : Sized C.r n S)
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k : J → ℕ),Extension C D f →
      (∀ j,k j < n (f j)) → Calc D k → Calc D (fun j => S (f j) (k j)) →
      Calc D (fun j => S (f j) (k j+1))) :
    Calc C (fun i => S i (n i)) := by
  have hu := Calc.while hs (fun i k => (k,S i k)) ((const C (0:ℕ)).pair h0)
    ((count_bounded hs).pair hb)
    (fun _ _ _ _ he _ h => h.fst.lt (he.lift hn))
    (fun _ _ _ _ he hk h => h.fst.succ.pair (step _ _ _ _ he hk h.fst h.snd))
  exact hu.snd

theorem pow {x : I → ℕ} (hx : Calc C x) (hn : Calc C n) (hs : Small C.r n) :
    Calc C fun i => x i ^ n i := by
  apply counted hn hs (fun i k => x i ^ k) ((const _ 1).congr (by simp))
  · apply Sized.bounded ((hx.size.add (Size.const _ 1)).pow hs)
    intro i k hk
    exact (Nat.pow_le_pow_left (Nat.le_succ (x i)) k).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hk)
  intro J D f k he hk hu hv
  exact (hv.mul (he.lift hx)).congr fun _ => (pow_succ _ _).symm

theorem pow_const {x : I → ℕ} (hx : Calc C x) (n : ℕ) :
    Calc C fun i => x i ^ n := hx.pow (const _ n) (Small.const _ _)

theorem factorial (hn : Calc C n) (hs : Small C.r n) : Calc C fun i => (n i).factorial := by
  apply counted hn hs (fun _ k => k.factorial) (const _ 1)
  · apply Sized.bounded ((hn.size.add (Size.const _ 1)).pow hs)
    intro i k hk
    refine (Nat.factorial_le hk).trans ?_
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
  intro J D f k he hk hu hv
  exact (hu.succ.mul hv).congr fun _ => (Nat.factorial_succ _).symm

end Calc


end JointAreaLaws.Code
