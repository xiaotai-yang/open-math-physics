import JointAreaLaws.Shadow.Gauge

/-! Extracting a requested accuracy and extending an approximation from sufficiently high precision. No accuracy promise is needed at an ambiguous comparison below the working threshold. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates
variable {I : Type} {G : Gauge I} {x y : I → ℝ} {a : I → ℚ} {n : I → ℕ}

theorem loss_iff {p k : ℕ} {x : ℝ} (h : k ≤ p) :
    2^p*x ≤ 2^k ↔ x ≤ tiny (p-k) := by
  rw [tiny,← one_div,le_div_iff₀ (by positivity)]
  conv_lhs =>
    lhs
    lhs
    rw [← Nat.add_sub_of_le h,pow_add]
  rw [mul_assoc,mul_le_iff_le_one_right (by positivity : (0:ℝ)<2^k),mul_comm x]

theorem Loss.precise (h : Loss G.w G.p x) (hn : Small G.w n) :
    ∃ k : ℕ,∀ i,G.high k i → x i ≤ Rates.tiny (n i) := by
  obtain ⟨m,hm,he⟩ := h
  obtain ⟨k,hk⟩ := hm.add hn
  refine ⟨k,?_⟩
  intro i hi
  have hu : m i+n i ≤ G.p i := (hk i).trans hi
  exact ((loss_iff (by omega : m i ≤ G.p i)).mp (he i)).trans
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem Loss.half (h : Loss G.w G.p x) :
    ∃ k : ℕ,∀ i,G.high k i → x i ≤ 1/2 := by
  simpa only [Rates.tiny,pow_one,one_div] using h.precise (G := G) (Small.const _ 1)

theorem on_high {A : Type} [Format A] {k : ℕ} {z : I → A}
    (h : Calc (G.above k).C (fun i => z i.val)) (c : A) :
    Calc G.C (fun i => if G.high k i then z i else c) := by
  apply (G.check k).cases
  · let f : {i // decide (G.high k i) = true} → Subtype (G.high k) :=
      fun i => ⟨i.val,of_decide_eq_true i.property⟩
    exact (h.pull f).congr fun i => by rw [if_pos (of_decide_eq_true i.property)]
  exact (Calc.const _ c).congr fun i => by rw [if_neg (fun hh => i.property (decide_eq_true hh))]

theorem Acc.of_high {k : ℕ} (hb : Moderate G.w fun i => |x i|)
    (h : Acc (G.above k) (fun i => x i.val)) : Acc G x := by
  obtain ⟨v,hv,ha⟩ := h.compute
  let y i := if h : G.high k i then v ⟨i,h⟩ else 0
  have hc : Calc (G.above k).C (fun i => y i.val) :=
    hv.congr fun i => by simp [y,i.property]
  have ht : Calc G.C y := (on_high (G := G) (k := k) (z := y) hc 0).congr fun i => by
    by_cases hi : G.high k i <;> simp [y,hi]
  refine ⟨hb,y,ht,Moderate.of_parts (b := G.high k) ?_ ?_⟩
  · exact Moderate.mono ha fun i => by simp [y,i.property];exact le_rfl
  have he := (Moderate.power (G.small k)).mul hb (fun _ => abs_nonneg _)
  refine (he.pull (@Subtype.val I (fun i => ¬G.high k i))).mono fun i => ?_
  have hi := not_le.mp i.property
  simp only [y,dif_neg i.property,Rat.cast_zero,zero_sub,abs_neg]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) (abs_nonneg _)

theorem Acc.extract (h : Acc G x) (hn : Small G.w n) :
    ∃ k : ℕ,∃ y : I → ℚ,Calc G.C y ∧ ∀ i,G.high k i → |(y i:ℝ)-x i| ≤ tiny (n i) := by
  obtain ⟨v,hv,ha⟩ := h.compute
  obtain ⟨k,hk⟩ := ha.precise (G := G) hn
  exact ⟨k,v,hv,hk⟩

theorem Soft.exactRat (h : Soft G a) (hb : Moderate G.w fun i => |(a i:ℝ)|) :
    Acc G fun i => (a i:ℝ) := by
  obtain ⟨k,hk⟩ := h
  exact Acc.of_high (k := k) hb (Acc.exactRat hk (hb.pull _))

theorem Soft.lower {A : Type} [Format A] {x : I → A} (h : Soft G x)
    (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) : Soft (G.atBits hc (G.digits.mono hn)) x := by
  obtain ⟨k,hk⟩ := h
  let H := G.atBits hc (G.digits.mono hn)
  exact ⟨k,hk.pull (fun i : Subtype (H.high k) =>
    (⟨i.val,i.property.trans (hn _)⟩ : Subtype (G.high k)))⟩


end JointAreaLaws.Shadow
