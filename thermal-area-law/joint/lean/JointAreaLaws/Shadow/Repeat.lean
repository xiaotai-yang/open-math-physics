import JointAreaLaws.Shadow.Decision

/-! Deterministic numerical recurrences on arrays and matrices. Complexity is polynomial in the register size and the iteration count. -/
noncomputable section
namespace JointAreaLaws.Shadow
open Bits Code Finset Gibbs Matrix Real
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {G : Gauge I} {D : Context J} {f : J → I}
    {X Y : I → Type} [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)]
    {S : Shape G X} {T : Shape G Y} {n : I → ℕ} {b : I → ℝ}

def recurrence (S : Shape G X) (hn : Calc G.C n) (hs : Small G.w n)
    (F : ∀ i,ℕ → X i → ℂ) (hb : Moderate G.w b)
    (h : ∀ i,∀ k ≤ n i,∀ x,‖F i k x‖ ≤ b i) : Iteration S Unit (fun _ => ℕ) where
  n := n
  count := hn
  length := hs
  ok _ k t := t = k
  tag _ _ := ()
  val := F
  bound := by
    intro J f k x hk hx
    refine ⟨Size.const _ (),?_⟩
    refine (hb.pull (fun j : Σ u : J,X (f u) => f j.1)).mono ?_
    intro j
    dsimp only;rw [hx]
    exact h _ _ (hk j.1) _

theorem Values.repeat (S : Shape G X) (hn : Calc G.C n) (hs : Small G.w n)
    (F : ∀ i,ℕ → X i → ℂ) (hb : Moderate G.w b)
    (h : ∀ i,∀ k ≤ n i,∀ x,‖F i k x‖ ≤ b i) (h₀ : Values S (fun i => F i 0))
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k p : J → ℕ)
      (he : Extension G.C D f) (hc : Calc D p) (hl : ∀ j,p j ≤ G.p (f j)),
      let U := (S.lift he).atBits hc ((he.small G.digits).mono hl)
      (∀ j,k j < n (f j)) → Calc D k →
      Values U (fun j => F (f j) (k j)) → Values U (fun j => F (f j) (k j+1))) :
    Values S (fun i => F i (n i)) := by
  let A := recurrence S hn hs F hb h
  have ha : A.Action := by
    intro J D f k p x he hc hl H U hk hx hv _ hy
    have heq : x = k := funext hx
    subst x
    exact ⟨fun j => k j+1,fun _ => rfl,Soft.of_calc (Calc.const _ ()),step J D f k p he hc hl hk hv hy⟩
  obtain ⟨y,hy,_,hv⟩ := A.run (fun _ => 0) (fun _ => rfl)
    (Soft.of_calc (Calc.const G.C ())) h₀ ha
  have e : y = n := funext hy
  subst y;exact hv

theorem Grid.repeat (S : Shape G X) (T : Shape G Y) (hn : Calc G.C n) (hs : Small G.w n)
    (F : ∀ i,ℕ → Matrix (X i) (Y i) ℂ) (hb : Moderate G.w b)
    (h : ∀ i,∀ k ≤ n i,∀ x y,‖F i k x y‖ ≤ b i) (h₀ : Grid S T (fun i => F i 0))
    (step : ∀ (J : Type) (D : Context J) (f : J → I) (k p : J → ℕ)
      (he : Extension G.C D f) (hc : Calc D p) (hl : ∀ j,p j ≤ G.p (f j)),
      let U := (S.lift he).atBits hc ((he.small G.digits).mono hl)
      let V := (T.lift he).atBits hc ((he.small G.digits).mono hl)
      (∀ j,k j < n (f j)) → Calc D k →
      Grid U V (fun j => F (f j) (k j)) → Grid U V (fun j => F (f j) (k j+1))) :
    Grid S T (fun i => F i (n i)) :=
  Values.repeat (S.prod T) hn hs (fun i k x => F i k x.1 x.2) hb
    (fun _ _ hk _ => h _ _ hk _ _) h₀ step


end JointAreaLaws.Shadow
