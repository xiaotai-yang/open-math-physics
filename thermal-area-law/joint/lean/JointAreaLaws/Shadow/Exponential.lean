import JointAreaLaws.Shadow.Represent

/-! A finite-stack algorithm for local matrix exponentials. Doubling takes as many matrix squarings as the requested number of precision bits. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

open Rates
variable {I : Type} {G : Gauge I} {X : I → Type} [∀ i,Fintype (X i)]
    [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]
    {S : Shape G X} {A V : ∀ i,Op (X i)} {b : I → ℝ} {n : I → ℕ}

theorem Grid.euler (h : Grid S S A) (hn : Calc G.C n) (hs : Small G.w n)
    (ha : ∀ i,‖A i‖ ≤ b i) (hm : Moderate G.w (fun i => exp (b i))) :
    Grid S S (fun i => Shadow.euler (n i) (A i)) := by
  have ht := Acc.tiny hn (G.base hs)
  have hv : Grid S S (fun i => beginStep (n i) (A i)) :=
    (Grid.one S).add (h.smul (Near.ofReal ht))
  apply Grid.repeat S S hn hs (fun i k => beginStep (n i) (A i) ^ (2^k)) hm
    (fun i k hk x y => (entry_le_norm _ _ _).trans (euler_power (ha i) hk))
    (hv.congr fun _ => by simp)
  intro J D f k p he hc hl U W hk hu hq
  apply (hq.mul hq).congr
  intro i;rw [pow_succ 2,show (2:ℕ)^k i*2 = 2^k i+2^k i from Nat.mul_two _,pow_add]

theorem Grid.exp_of_close (ha : ∀ i,‖A i‖ ≤ b i) (hv : ∀ i,‖V i‖ ≤ b i)
    (hm : Moderate G.w (fun i => exp (b i)))
    (hp : Grid S.fresh S.fresh (fun j => V j.1))
    (he : Loss G.w G.p fun i => ‖V i-A i‖) :
    Grid S S (fun i => NormedSpace.exp (A i)) := by
  have hq : Grid S.fresh S.fresh (fun j => Shadow.euler (G.p j.1) (V j.1)) :=
    hp.euler (G.ext.lift G.precision) G.allow (fun _ => hv _)
      ((hm.pull Prod.fst).enlarge G.widen)
  have hb (i) : 0 ≤ b i := (norm_nonneg _).trans (ha i)
  have hr : Moderate G.w b := hm.mono fun i => by linarith [add_one_le_exp (b i)]
  have hl := ((hr.pow hb (Small.const _ 2)).scale 2 (by norm_num)).mul hm (fun _ => (exp_pos _).le)
  apply Grid.close (P := fun i => Shadow.euler (G.p i) (V i))
    (hm.mono fun i => (Process.Expansion.exact_exp (ha i)).value) hq
  exact ((he.add ((Loss.tiny _ _).mul hl (by intros;positivity))).mul hm
    (fun _ => (exp_pos _).le)).mono fun i => euler_error _ (ha i) (hv i)

theorem Grid.exp (h : Grid S S A) (ha : ∀ i,‖A i‖ ≤ b i)
    (hm : Moderate G.w (fun i => Real.exp (b i))) :
    Grid S S (fun i => NormedSpace.exp (A i)) := by
  obtain ⟨V,he,hv⟩ := h.extract
  obtain ⟨k,hk⟩ := he.half (G := G)
  let f := @Subtype.val I (G.high k)
  let H := G.above k
  let U := S.above k
  have ht : Grid U.fresh U.fresh (fun j => V (f j.1)) :=
    hv.pull (fun j : Subtype (G.high k) × ℕ => (j.1.val,j.2))
  have hw : ∀ i,‖V (f i)‖ ≤ b (f i)+1 := by
    intro i;linarith [ha (f i),norm_sub_norm_le (V (f i)) (A (f i)),hk (f i) i.property]
  have hx : Moderate H.w (fun i => Real.exp (b (f i)+1)) :=
    ((hm.pull f).mul (Moderate.const _ (Real.exp 1)) (fun _ => (exp_pos _).le)).mono
      fun _ => (exp_add ..).le
  have hg := Grid.exp_of_close (G := H) (S := U) (A := fun i => A (f i))
    (V := fun i => V (f i)) (b := fun i => b (f i)+1)
    (fun i => by linarith [ha (f i)]) hw hx ht (he.pull f)
  apply Near.of_high (G := (S.prod S).focus) (k := k)
  · exact (hm.pull Sigma.fst).mono fun j => (entry_le_norm _ _ _).trans
      (Process.Expansion.exact_exp (ha j.1)).value
  let u (j : Subtype ((S.prod S).focus.high k)) : Sigma (fun i => X (f i) × X (f i)) :=
    ⟨⟨j.val.1,j.property⟩,j.val.2⟩
  exact Near.pull (G := (U.prod U).focus) (z := fun j =>
    NormedSpace.exp (A (f j.1)) j.2.1 j.2.2) hg u


end JointAreaLaws.Shadow
