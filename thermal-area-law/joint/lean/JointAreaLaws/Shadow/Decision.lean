import JointAreaLaws.Shadow.Iteration

/-! Discrete choices separated by a margin. Either branch may be taken in the overlap, and a single decision is used for every coordinate. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {S : Shape G X} {T : Shape G Y} {x b : I → ℝ} {m : I → Bool}
    {a : ∀ i,X i → ℂ} {P : ∀ i,Matrix (X i) (Y i) ℂ} {z : I → ℂ} {n : I → ℕ}

theorem Values.lower (h : Values S a) (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) :
    Values (S.atBits hc (G.digits.mono hn)) a := by
  apply Values.intro
  intro J D f x he hx
  have hv : Extension G.C D f := he
  exact (h.visit hv hx).lower (hv.lift hc) (fun _ => hn _)

theorem Grid.lower (h : Grid S T P) (hc : Calc G.C n) (hn : ∀ i,n i ≤ G.p i) :
    Grid (S.atBits hc (G.digits.mono hn)) (T.atBits hc (G.digits.mono hn)) P :=
  Values.lower (S := S.prod T) (a := fun i p => P i p.1 p.2) h hc hn

theorem Soft.cut (h : Soft G m) (b : I → Prop) : Soft (G.cut b) (fun j => m j.val) := h.pull _

theorem Near.split (hm : Soft G m)
    (ht : Near (G.cut (fun i => m i = true)) (fun j => z j.val))
    (hf : Near (G.cut (fun i => m i ≠ true)) (fun j => z j.val)) : Near G z := by
  obtain ⟨k,hk⟩ := hm
  apply Near.of_high (G := G) (k := k) (Moderate.of_parts ht.bound hf.bound)
  apply Near.cases hk
  · exact ht.pull (fun j : {i : Subtype (G.high k) // m i.val = true} =>
      (⟨j.val.val,j.property⟩ : {i // m i = true}))
  exact hf.pull (fun j : {i : Subtype (G.high k) // m i.val ≠ true} =>
    (⟨j.val.val,j.property⟩ : {i // m i ≠ true}))

theorem Values.split (hm : Soft G m)
    (ht : Values (S.pull (@Subtype.val I (fun i => m i = true))) (fun j => a j.val))
    (hf : Values (S.pull (@Subtype.val I (fun i => m i ≠ true))) (fun j => a j.val)) :
    Values S a := by
  apply Values.intro
  intro J D f x he hx
  apply Near.split (hm.lift he)
  · let p j := m (f j) = true
    have hu : Extension (G.cut (fun i => m i = true)).C (D.restrict p)
        (fun j => ⟨f j.val,j.property⟩) := he.restrict _
    exact ht.visit hu (x := fun j => x j.val) (hx.pull Subtype.val)
  let p j := m (f j) ≠ true
  have hu : Extension (G.cut (fun i => m i ≠ true)).C (D.restrict p)
      (fun j => ⟨f j.val,j.property⟩) := he.restrict _
  exact hf.visit hu (x := fun j => x j.val) (hx.pull Subtype.val)

theorem Acc.sign (h : Acc G x) (hp : ∀ i,0 < b i)
    (hm : Moderate G.w (fun i => (b i)⁻¹)) :
    ∃ m : I → Bool,Soft G m ∧ ∀ i,if m i then -b i ≤ x i else x i ≤ b i := by
  obtain ⟨v,hv,he⟩ := h.compute
  obtain ⟨k,hk⟩ := (he.mul hm (fun i => (inv_pos.mpr (hp i)).le)).half (G := G)
  let m i := if G.high k i then decide (0 ≤ v i) else decide (0 ≤ x i)
  refine ⟨m,⟨k,(((Calc.const _ 0).qle hv).restrict _).congr (fun i => by
    simp [m,i.property])⟩,?_⟩
  intro i
  by_cases hi : G.high k i
  · have hh := hk i hi
    rw [← div_eq_mul_inv,div_le_iff₀ (hp i)] at hh
    have hu := abs_le.mp hh
    by_cases ht : 0 ≤ v i
    · have ha : (0:ℝ) ≤ v i := by exact_mod_cast ht
      simp only [m,if_pos hi,decide_eq_true ht,if_true]
      linarith [hp i]
    have ha : (v i:ℝ) < 0 := by exact_mod_cast (not_le.mp ht)
    simp only [m,if_pos hi,decide_eq_false ht,Bool.false_eq_true,if_false]
    linarith [hp i]
  simp only [m,if_neg hi,decide_eq_true_eq]
  split <;> linarith [hp i]

theorem Acc.pivot (h : Acc G (fun i => (x i)^2)) (hx : ∀ i,0 ≤ x i)
    (hb : Acc G b) (hp : ∀ i,0 < b i)
    (hm : Moderate G.w (fun i => (b i)⁻¹)) :
    ∃ m : I → Bool,Soft G m ∧ ∀ i,if m i then b i ≤ x i else x i ≤ 2*b i := by
  have hd := (hb.pow 2).add (hb.pow 2)
  have hl := hm.pow (fun i => (inv_pos.mpr (hp i)).le) (Small.const _ 2)
  obtain ⟨m,hc,he⟩ := (h.sub hd).sign (b := fun i => (b i)^2)
    (fun i => pow_pos (hp i) _) (hl.mono fun i => (inv_pow ..).symm.le)
  refine ⟨m,hc,fun i => ?_⟩
  have hu := he i
  split <;> split at hu <;> first | contradiction | nlinarith [hp i,hx i]


end JointAreaLaws.Shadow
