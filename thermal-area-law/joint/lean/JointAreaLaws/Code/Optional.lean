import JointAreaLaws.Code.Input

/-! Optional registers for an empty interval or an empty partial product. The encoding is a list of length zero or one. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {I J A B : Type} [Format A] [Format B] {C : Context I}
  {v : I → Option A} {x : I → A} {r : I → ℕ}

instance : Format (Option A) :=
  ⟨fun a => bits a.toList,scanner Option.toList⟩

theorem Calc.some (h : Calc C x) : Calc C (fun i => Option.some (x i)) :=
  (h.cons (Calc.const _ [])).recode fun _ => rfl

theorem Calc.isSome (h : Calc C v) : Calc C fun i => (v i).isSome :=
  (h.recode (g := fun i => (v i).toList) (fun _ => rfl)).full.congr fun i => by
    cases v i <;> rfl

theorem Calc.force {x : I → A} (h : Calc C fun i => Option.some (x i)) : Calc C x :=
  (h.recode (g := fun i => [x i]) (fun _ => rfl)).uncons.fst

theorem Calc.option (h : Calc C v) (F : I → B)
    (hn : ∀ (J : Type) (D : Context J) (f : J → I),Extension C D f →
      (∀ j,v (f j) = none) → Calc D (fun j => F (f j)))
    (hs : ∀ (J : Type) (D : Context J) (f : J → I) (a : J → A),Extension C D f →
      (∀ j,v (f j) = Option.some (a j)) → Calc D a → Calc D (fun j => F (f j))) :
    Calc C F := by
  apply h.isSome.cases
  · let b i := (v i).isSome = true
    let a (i : Subtype b) := (v i.val).get i.property
    have ha (i : Subtype b) : v i.val = Option.some (a i) := (Option.some_get _).symm
    exact hs _ _ Subtype.val a (Extension.pull _ _) ha ((h.restrict _).congr ha).force
  exact hn _ _ Subtype.val (Extension.pull _ _)
    fun j => by simpa using j.property

theorem Size.option {n : I → ℕ} (hn : Small r n)
    (h : ∀ i,∀ a ∈ v i,(bits a).length ≤ n i) : Size r v := by
  refine (hn.add_right 2).mono ?_
  intro i
  change (bits (v i).toList).length ≤ _
  cases he : v i with
  | none => simp
  | some a =>
    have ht := h i a he
    simp;omega


end JointAreaLaws.Code
