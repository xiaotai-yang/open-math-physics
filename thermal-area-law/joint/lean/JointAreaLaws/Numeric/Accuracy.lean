import JointAreaLaws.Numeric.Log

/-! From the rounded transfer tree to a rational log-partition answer, with a priori bounds on the number of terms in the series. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Channel Boundary Kernel Process Port Loop
variable {m n d p q h : ℕ} [NeZero d]
    {J X Y Z : Type} [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {E : Finset (Fin m) → Energy (Fin m → X × Y × Z)}
    {P : Fin m → Data d J X Y Z} {B : Fin m → Op (Z × Y)}
    {z : ℂ} {r c w x η ε δ γ : ℝ}

omit [DecidableEq J] in
theorem Block.log_length {P : Block J} (h : P.Small p) :
    Numeric.digits P.integer.natAbs ≤ Fintype.card J + p + 2 := by
  have hc : |P.integer| ≤ (Fintype.card J:ℤ)*2^(p+2) := by
    rw [integer]
    apply (abs_sum_le_sum_abs _ _).trans
    have ht (i : J) : |(P.digits i i).1| ≤ (2:ℤ)^(p+2) := by
      have he := (le_max_left (P.digits i i).1.natAbs (P.digits i i).2.natAbs).trans (h.digit i i)
      have ht := Nat.cast_le (α := ℤ) |>.mpr he
      simpa only [Nat.cast_natAbs,Int.cast_id,Nat.cast_pow,Nat.cast_ofNat] using ht
    apply (sum_le_sum fun i _ => ht i).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul]
  by_cases hz : P.integer.natAbs = 0
  · rw [Numeric.digits,hz,show Nat.log2 0 = 0 from rfl];omega
  rw [Numeric.digits,Nat.succ_le_iff,Nat.log2_lt hz]
  have he : P.integer.natAbs ≤ Fintype.card J*2^(p+2) := by
    apply (Nat.cast_le (α := ℤ)).mp;simpa [Nat.cast_natAbs]
  rw [add_assoc,pow_add]
  exact he.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

def maxCount (J : Type) [Fintype J] (p q m : ℕ) :=
  m * (q+Block.stepBits J p) + (Fintype.card J+p+2) + 1

theorem Tree.log_error [Nonempty J] {P : Block J} {L : List (Source J)}
    (h : Tree p q L P) (e : ℕ) {z δ : ℝ} (hz : 0 < z)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (he : |(trace P.value).re-z| ≤ δ*z) :
    |(P.log e:ℝ)-log z| ≤ maxCount J p q L.length / (2:ℝ)^e + 2*δ := by
  obtain ⟨ht,hl⟩ := log_stability hz hd hd' he
  apply (abs_sub_le _ (log (trace P.value).re) _).trans
  refine add_le_add ((log_bound e ht).trans ?_) hl
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs := Block.log_length h.small
  have hm := h.magnitude
  exact_mod_cast (show P.power.natAbs+Numeric.digits P.integer.natAbs+1 ≤ maxCount J p q L.length
    by unfold maxCount;omega)

def discrepancy (ε δ : ℝ) := ε^2+2*ε+2*δ*(exp 2)^2

theorem answer (hm : 0 < m) {G : Fin m → Energy (X × Y × Z)}
    (hcirc : Process.Circuit (buffer X (pairGates (finRotate m) B)) G E z (ticks n) x η)
    (hh : ticks n*η ≤ 1) (hv : ∀ i,Realized n (P i) (G i) z r)
    (hr0 : 0 ≤ r) (hc0 : 1 ≤ c) (safe : ∀ i,Safe n (P i) c)
    (ht : ticks n*z.re = 1/2) (hw : 0 < w) (hw' : w ≤ 1)
    (he : Fintype.card (Fin m)*(r/w) ≤ 1) (j : J) (s : Finset (Fin m))
    (ha : overhead m r (ticks n*η) w ≤ ε)
    {Q : Block (Double J)} (hQ : Tree p q (List.ofFn (scores n B P j s hw hw')) Q)
    (hp : 0 < p)
    (hd : Tree.growth (Double J) ((w^2)⁻¹*(c^3)^2) p m ≤ δ) (hd' : δ ≤ 1/2)
    (he0 : 0 ≤ discrepancy ε δ) (he' : discrepancy ε δ ≤ 1/2)
    (hγ : maxCount (Double J) p q m / (2:ℝ)^h + 2*discrepancy ε δ ≤ γ) :
    |(Q.log h:ℝ) - log (Process.total w E (upper s))| ≤ γ := by
  letI : Nonempty J := ⟨j⟩
  have hu := score_bound hm hcirc hh hv hr0 hc0 safe ht hw hw' he j s ha hQ hp hd hd'
  have hz := total_pos hw E (R := upper s) ⟨s,by simp [upper]⟩
  have hh' := hQ.log_error h hz he0 he' hu
  rw [List.length_ofFn] at hh'
  exact hh'.trans hγ


end JointAreaLaws.Numeric
