import JointAreaLaws.Code.Tabulate

/-! A digit bound for reductions whose numerical height grows at most multiplicatively. It covers rational sums with different denominators. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I A : Type} [Format A] {C : Context I} {r : I → ℕ}
    {L : I → List A}

structure Gauge (A : Type) [Format A] where
  val : A → ℕ
  large : ∀ a,(val a).size ≤ (bits a).length
  small : ∀ a,(bits a).length ≤ 4*(val a).size+4

def Balanced (g : Gauge A) (f : A → A → A) : Prop :=
  ∀ a b,g.val (f a b) ≤ 2*g.val a*g.val b

theorem foldHeight (g : Gauge A) {f : A → A → A} (hf : Balanced g f)
    (init : A) (l : List A) (d : ℕ) (h : ∀ a ∈ l,(bits a).length ≤ d) :
    g.val (l.foldl f init) ≤ g.val init*(2^(d+1))^l.length := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    have hu := ih (f init a) (fun x hx => h _ (by simp [hx]))
    have ha := Nat.size_le.mp ((g.large a).trans (h a (by simp)))
    rw [List.foldl_cons,List.length_cons,pow_succ',← Nat.mul_assoc]
    apply hu.trans
    apply Nat.mul_le_mul_right
    exact (hf _ _).trans ((Nat.mul_le_mul_left _ ha.le).trans_eq
      (by rw [pow_succ];ring))

theorem Size.fold (hl : Size r L) (g : Gauge A)
    {f : A → A → A} (hf : Balanced g f) (init : A) :
    Size r fun i => (L i).foldl f init := by
  let d := fun i => (bits (L i)).length
  have ht : Small r d := hl
  have hpow := (Small.nat_size (x := fun i => 2^(d i+1))
    (show Small r (fun i => (2^(d i+1)).size) by
      simp only [Nat.size_pow];exact (ht.add_right _).add_right _)).pow hl.magnitudes
  have hs := (Size.const r (g.val init)).mul hpow
  have hv := hs.below (x := fun i => g.val ((L i).foldl f init))
    (fun i => foldHeight g hf init (L i) (d i) (fun _ hx => item_length hx))
  exact ((hv.nat.scale 4).add_right 4).mono fun _ => g.small _

theorem Calc.reduce (h : Calc C L) (g : Gauge A) (init : A)
    (f : A → A → A) (hf : Balanced g f)
    (step : ∀ (J : Type) (D : Context J) (u v : J → A),Calc D u → Calc D v →
      Calc D fun j => f (u j) (v j)) :
    Calc C fun i => (L i).foldl f init := by
  apply h.foldl (fun _ => f) (const _ init) _ (fun _ _ _ _ _ _ hu hv => step _ _ _ _ hv hu)
  exact ((h.size.reindex owner).sub
    (u := fun j => (L (owner j)).take (turn j)) (fun _ => List.take_sublist _ _)).fold g hf init

def natural : Gauge ℕ where
  val n := n+1
  large n := by
    rw [digits_count,Nat.size_le]
    have ht := Nat.lt_size_self n
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show n.size+1 ≤ 2*n.size+1 by omega)
    rw [pow_succ] at hh;omega
  small n := by rw [digits_count];have := Nat.size_le_size (show n ≤ n+1 by omega);omega

def signed : Gauge ℤ where
  val n := n.natAbs+1
  large n := by
    rw [int_bits,pair_length,bit_bool,List.length_singleton,digits_count,Nat.size_le]
    dsimp only
    have ht := Nat.lt_size_self n.natAbs
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n.natAbs.size+1 ≤ 1+(2*n.natAbs.size+1) by omega)
    rw [pow_succ] at hh;omega
  small n := by
    rw [int_bits,pair_length,bit_bool,List.length_singleton,digits_count]
    have := Nat.size_le_size (show n.natAbs ≤ n.natAbs+1 by omega);dsimp only;omega

def rational : Gauge ℚ where
  val q := max q.num.natAbs q.den
  large q := by
    rw [rat_bits,pair_length,int_bits,pair_length,bit_bool,List.length_singleton,
      digits_count,digits_count]
    dsimp only
    rcases le_total q.num.natAbs q.den with h|h
    · rw [max_eq_right h];omega
    rw [max_eq_left h];omega
  small q := by
    rw [rat_bits,pair_length,int_bits,pair_length,bit_bool,List.length_singleton,
      digits_count,digits_count]
    dsimp only
    have := Nat.size_le_size (le_max_left q.num.natAbs q.den)
    have := Nat.size_le_size (le_max_right q.num.natAbs q.den)
    omega

theorem rational_mul : Balanced rational (· * ·) := by
  intro a b
  simp only [rational,Rat.num_mul,Rat.den_mul]
  apply max_le
  · apply (Int.natAbs_ediv_le_natAbs _ _).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (le_max_left _ _)
  apply (Nat.div_le_self _ _).trans
  exact Nat.mul_le_mul (by omega) (le_max_right _ _)

theorem rational_add : Balanced rational (· + ·) := by
  intro a b
  simp only [rational,Rat.add_def,Rat.num_normalize,Rat.den_normalize]
  apply max_le
  · apply (Int.natAbs_ediv_le_natAbs _ _).trans
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_comm b.num.natAbs,
      Nat.mul_assoc,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))
      (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))
  apply (Nat.div_le_self _ _).trans
  exact Nat.mul_le_mul (by omega) (le_max_right _ _)


end JointAreaLaws.Code
