import JointAreaLaws.Wiring.Scalar
import JointAreaLaws.Code.Result

/-! Selecting the evolution regime from the rational temperature in the shared context. Both alternatives produce the same external output format. -/
noncomputable section
namespace JointAreaLaws.Wiring
open Bits Code Finset Gibbs Matrix Real Rates Shadow
open Shadow (Gauge)
open Packing Input Engine
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {I J : Type} {d R t : ℕ} {M : Mode} {C : Context I} {T : Tape I}
    {D : Context J} {g : J → I} {f : I → Job M d R t}

open Box.Local
namespace Setup
variable (h : Setup C T f) (hm : Packing.Suitable M d R t)
include h hm

theorem run (Q : Code.Request (Job M d R t))
    (body : ∀ (J : Type) (g : J → I) (X : J → Type) (B : Type) [Format B] (K : J → Type)
      [∀ j,Fintype (K j)] [∀ j,DecidableEq (K j)]
      (U : Device (C.pull g) (T.pull g) (fun j => f (g j)) X B)
      (s : Bool) (V : Shadow.Shape (Engine.zero U.setup.known) K) (a : ∀ j,K j),
      U.Ready s V a → (Q.pull (fun j => f (g j))).run (T.pull g)) :
    (Q.pull f).run T := by
  have hh := h.context.read (h.B.qle (Calc.const C 1))
  apply Code.Request.both _ hh
  · let g := @Subtype.val I (fun i => decide ((f i).B ≤ 1) = true)
    apply (h.pull g).select hm (Or.inl ?_) (body _ g)
    intro i
    have he : (f (g i)).B ≤ 1 := of_decide_eq_true i.property
    exact_mod_cast he
  let g := @Subtype.val I (fun i => decide ((f i).B ≤ 1) ≠ true)
  apply (h.pull g).select hm (Or.inr ?_) (body _ g)
  intro i
  have he : ¬ (f (g i)).B ≤ 1 := fun h => i.property (decide_eq_true h)
  exact_mod_cast (lt_of_not_ge he).le
end Setup

def scalarGoal (M : Mode) (d R t : ℕ) : Code.Request (Job M d R t) where
  result _ := Gaussian × Gaussian
  encode _ z := bits z
  price _ _ := 1
  valid j z := ‖value z.1-j.H.otoc j.s j.left.V j.right.V‖ ≤ j.ε ∧
    ‖value z.2-j.H.twoPoint j.s j.left.V j.right.V‖ ≤ j.ε

theorem scalars (hm : Packing.Suitable M d R t) :
    (scalarGoal M d R t).run (Input.raw id) := by
  let F := id (α := Job M d R t)
  obtain ⟨h,hp⟩ := setup_complete F
  apply h.run hm (scalarGoal M d R t)
  intro J g X B _ K _ _ U s V a H
  have hv := hp.lift (Extension.pull _ g)
  obtain ⟨z,hz,he⟩ := H.otoc hv
  obtain ⟨v,hw,hu⟩ := H.twoPoint hv
  exact ⟨fun j => (z j,v j),(hz.pair hw).read,Small.const _ 1,fun i => ⟨he i,hu i⟩⟩

theorem scalar_machine (hm : Packing.Suitable M d R t) :
    ∃ (P : Machine) (K : ℝ),0 < K ∧
    ∀ b : ℝ,0 < b → ∀ (Λ : Box 1 d) (H : Λ.Local R b) (ε s : ℝ),
      Tolerance Λ.length ε → M.accepts s →
      let p := precision M.a Λ.length b (b*s) ε
      ∀ (V W : Op Λ.Config) (w v₁ v₂ : Word),H.Input p (accuracy ε) w →
      ProbeInput t p V v₁ → ProbeInput t p W v₂ →
      ∃ (x y : Gaussian) (n : ℕ),
        P.Runs (w ++ fixed p (b*s) ++ v₁ ++ v₂) (gaussian x ++ gaussian y) n ∧
        BitBudget Λ.length n (K * M.rate b s (accuracyScale Λ.length ε)) ∧
        ‖value x-H.otoc s V W‖ ≤ ε ∧ ‖value y-H.twoPoint s V W‖ ≤ ε := by
  obtain ⟨z,hz,hs,he⟩ := scalars hm
  obtain ⟨P,K,hK,hh⟩ := compile_run (id : Job M d R t → _) hz hs
  refine ⟨P,K,hK,?_⟩
  intro b hb Λ H ε s hε hw p V W w v₁ v₂ hL hV hW
  obtain ⟨U,rfl,rfl⟩ := observable hV
  obtain ⟨Y,rfl,rfl⟩ := observable hW
  obtain ⟨h₀,l,hl,ht,rfl⟩ := hL
  let j := fromList M hb hε hw U Y H h₀ l hl ht
  obtain ⟨n,hn,hb',_⟩ := hh j
  simp only [id_eq,Experiment.wire,Source.wire] at hn
  exact ⟨(z j).1,(z j).2,n,hn,hb',he j⟩


end JointAreaLaws.Wiring
