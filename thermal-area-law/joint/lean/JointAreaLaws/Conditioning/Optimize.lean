import JointAreaLaws.Conditioning.Oracle

/-! From approximate integer conditional scores to a bounded number of sequential sweeps for the whole interval. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {P : I → Field.Pair Y Z} {b w p g : ℝ} {i : I} {H : Line I X Y Z}

def Splittable (H : Line I X Y Z) (w b g : ℝ) (P : I → Field.Pair Y Z) (i : I) :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (_ : Nonempty A) (_ : Nonempty B)
    (L : Op (A × Y)) (N : Op (B × Z)) (R : Op (X × Y)) (S : Op (X × Z))
    (c d : ℝ) (E : Energy (A × B)) (G : Energy X),
    Window L R c ∧ Window N S d ∧ H.site i = center R S ∧ View H w P i (outside L N) ∧
    2*radius (outside L N) (center R S) E G ≤ b ∧ c+d+1 ≤ g

namespace Params

structure Valid (q : Params Y Z) : Prop where
  axes : ∀ u,u ∈ q.axes
  pos : 0 < q.mesh
  small : q.mesh ≤ 1
  fine : Fintype.card (Axis Y Z)*(2*(6*q.bound)*((2+6)*q.mesh)) ≤ 1
  long : q.bound < q.steps*q.mesh^2

def choose (q : Params Y Z) (s : Index Y Z → ℤ) :=
  q.fields (minimizes q.axes s q.steps).1

variable {q : Params Y Z}

theorem single (hq : q.Valid) (hw : 0 < w) (ht : tax X w * exp g ≤ p)
    (h : Splittable H w q.bound g P i) {s : Index Y Z → ℤ}
    (hs : q.queries H w P i s) :
    (q.choose s).herm ∧ (q.choose s).small (2*q.bound) ∧
    Flags.Reset i (weight H w P) (weight H w (Function.update P i (q.choose s))) p := by
  obtain ⟨A,B,_,_,_,_,_,_,L,N,R,S,c,d,E,G,h₁,h₂,hk,hv,hb,hg⟩ := h
  have he := near_score hv hw hs
  rw [hk] at he
  obtain ⟨hu,hr,hl⟩ := search_value h₁ h₂ E G q.y q.z q.axes hq.axes hb
    hq.pos hq.small hq.fine hq.long s he
  have hU : (q.choose s).herm := q.fields_h _
  refine ⟨hU,⟨hu,hr⟩,hv.reset hw hU ?_ ht⟩
  rw [hk];exact hl.trans (add_le_add le_rfl hg)

abbrev Scores (I Y Z : Type) := (I → Field.Pair Y Z) → I → Index Y Z → ℤ

def set (q : Params Y Z) (s : Scores I Y Z) (P : I → Field.Pair Y Z) (i : I) :=
  Function.update P i (q.choose (s P i))

variable {s : Scores I Y Z}

def Correct (q : Params Y Z) (H : Line I X Y Z) (w : ℝ) (s : Scores I Y Z) :=
  ∀ P,Ready q.bound P → ∀ i,q.queries H w P i (s P i)

theorem rule (hq : q.Valid) (hw : 0 < w) (ht : tax X w * exp g ≤ p)
    (h : ∀ P,Ready q.bound P → ∀ i,Splittable H w q.bound g P i)
    (hs : q.Correct H w s) :
    Flags.Rule (weight H w) (Ready q.bound) (q.set s) p := by
  refine ⟨le_trans (mul_pos (tax_pos X hw) (exp_pos _)).le ht,
    fun _ _ => weight_nn _ _ _,?_,?_⟩
  · intro P hp i
    obtain ⟨hu,hv,_⟩ := single hq hw ht (h P hp i) (hs P hp i)
    exact ⟨update_legal hp.1 hu _,update_bounded hp.2 hv _⟩
  exact fun P hp i => (single hq hw ht (h P hp i) (hs P hp i)).2.2

def improve (q : Params Y Z) (s : Scores I Y Z) (l : List I) (k : ℕ) (P : I → Field.Pair Y Z) :=
  (l.foldl (q.set s))^[k] P

theorem finish (hq : q.Valid) (hw : 0 < w) (ht : tax X w * exp g ≤ p)
    (h : ∀ P,Ready q.bound P → ∀ i,Splittable H w q.bound g P i) (hs : q.Correct H w s)
    (hp : Ready q.bound P) {l : List I} (hl : ∀ i,i ∈ l) {ε B : ℝ} {k : ℕ}
    (he : 0 < ε) (he' : ε ≤ 1) (hm : l.length*p ≤ ε/8)
    (hb : Flags.mass (weight H w P) ≤ exp B * weight H w P ∅)
    (hk : B-log (ε/2) ≤ k/2) :
    let Q := q.improve s l k P
    Ready q.bound Q ∧ Flags.mass (weight H w Q) ≤ (1+ε)*weight H w Q ∅ := by
  obtain ⟨hr,hz,hf⟩ := (rule hq hw ht h hs).optimize hl hp he he' hm hb hk
  rw [← hz] at hf
  exact ⟨hr,hf⟩

end Params


end JointAreaLaws.Conditioning
