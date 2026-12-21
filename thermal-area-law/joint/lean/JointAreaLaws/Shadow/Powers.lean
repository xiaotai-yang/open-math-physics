import JointAreaLaws.Shadow.Repeat

/-! Repeated powers of a complex number, with an exponent that can depend on the input. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I : Type} {G : Gauge I} {n k : I → ℕ} {x : I → ℂ}

theorem Near.repeat (hn : Calc G.C n) (hs : Small G.w n)
    (F : I → ℕ → ℂ) {b : I → ℝ} (hb : Moderate G.w b)
    (h : ∀ i,∀ k ≤ n i,‖F i k‖ ≤ b i) (h₀ : Near G (fun i => F i 0))
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k p : J → ℕ)
      (he : Extension G.C D f) (hc : Calc D p) (hl : ∀ j,p j ≤ G.p (f j)),
      let H := (G.lift he).atBits hc ((he.small G.digits).mono hl)
      (∀ j,k j < n (f j)) → Calc D k →
      Near H (fun j => F (f j) (k j)) → Near H (fun j => F (f j) (k j+1))) :
    Near G (fun i => F i (n i)) := by
  let S := Shape.fixed G (Fintype.equivFin Unit)
  have hi : S.index (fun _ => ()) := Calc.const G.C ((Fintype.equivFin Unit) ()).val
  have hu : Values S (fun i _ => F i (n i)) := by
    apply Values.repeat S hn hs (fun i k _ => F i k) hb (fun i k hk _ => h i k hk) (h₀.lift S.keep)
    intro J D f k p he hc hl U hk hv hy
    have ht : U.index (fun _ => ()) := hi.lift he
    exact (step J D f k p he hc hl hk hv (hy.get ht)).lift U.keep
  exact hu.get hi

theorem Near.pow (h : Near G x) (hn : Calc G.C n) (hs : Small G.w n) :
    Near G fun i => x i ^ n i := by
  have hu : Moderate G.w fun i => ‖x i‖+1 := h.bound.add (Moderate.const _ 1)
  apply Near.repeat hn hs (fun i k => x i^k) (hu.pow (by intros;positivity) hs)
    _ ((Near.one _).congr fun _ => (pow_zero _).symm)
  · intro J D f k p he hc hl H hk hv hy
    exact (hy.mul ((h.lift he).lower hc hl)).congr fun _ => (pow_succ _ _).symm
  intro i k hk
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_left (norm_nonneg _)) hk)

theorem Near.fixedPower (h : Near G x) (n : ℕ) : Near G fun i => x i^n :=
  h.pow (Calc.const _ n) (Small.const _ n)


end JointAreaLaws.Shadow
