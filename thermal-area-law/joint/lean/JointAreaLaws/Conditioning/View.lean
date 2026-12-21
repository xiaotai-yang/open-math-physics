import JointAreaLaws.Conditioning.Plug

/-! Reduction to exterior registers. Mixing over flags needs no commutativity of the quantum fields or boundary interactions. -/
noncomputable section
namespace JointAreaLaws.Conditioning
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Field Search Stitch
variable {I J D A B X Y Z : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype D] [DecidableEq D] [Nonempty D]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {i : I} {w : ℝ} {P : I → Field.Pair Y Z}
    {H : Line I X Y Z} {F : J → Op (A × Y)} {G : D → Op (B × Z)}

abbrev Others (i : I) := ↥((Flags.marked i)ᶜ : Finset (Finset I))

theorem omit_self (U : Others i) : i ∉ U.val := by
  simpa [Flags.marked] using U.property

omit [DecidableEq J] [Nonempty J] [DecidableEq D] [Nonempty D] in
theorem others_sum (σ : J × D ≃ Others i) (f : Finset I → ℝ) :
    ∑ S ∈ (Flags.marked i)ᶜ,f S = ∑ j,∑ d,f (σ (j,d)).val := by
  rw [← sum_attach]
  exact (σ.sum_comp (fun F => f F.val)).symm.trans (Fintype.sum_prod_type _)

structure Split (H : Line I X Y Z) (w : ℝ) (P : I → Field.Pair Y Z)
    (i : I) (F : J → Op (A × Y)) (G : D → Op (B × Z))
    (σ : J × D ≃ Others i) (e : ((A × B) × X) × Y × Z ≃ (I → X × Y × Z)) : Prop where
  left : ∀ j,(F j).IsHermitian
  right : ∀ d,(G d).IsHermitian
  expression : ∀ j d K,
    let s := (σ (j,d)).val
    renameOp e (insertAt H P i s K) - (toll w s:ℂ) • 1 =
      shared (outside (F j) (G d)) K

theorem Split.view {σ : J × D ≃ Others i} {e : ((A × B) × X) × Y × Z ≃ (I → X × Y × Z)}
    (h : Split H w P i F G σ e) (hp : Legal P) (hw : 0 < w) :
    View H w P i (outside (env F) (env G)) := by
  constructor
  · rw [yes,others_sum σ,keep_sum h.left h.right (H.good i)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
    rw [shifted_weight H hp hw e,keep_at H P (omit_self (σ (j,d))),h.expression]
  intro U hu
  rw [no,insert_sum,others_sum σ,remove_sum h.left h.right hu.total]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  rw [removed_weight H hp hw e (omit_self (σ (j,d))) hu,h.expression,
    remove_eq (outside_h (h.left j) (h.right d)) _ hu,exp_add,exp_log (by positivity),tax]
  ring

theorem Split.splittable {σ : J × D ≃ Others i} {e : ((A × B) × X) × Y × Z ≃ (I → X × Y × Z)}
    (h : Split H w P i F G σ e) (hp : Legal P) (hw : 0 < w)
    {R : Op (X × Y)} {S : Op (X × Z)} {u v b g : ℝ}
    (hl : Window (env F) R u) (hr : Window (env G) S v)
    (hk : H.site i = center R S)
    (E : Energy ((J × A) × (D × B))) (K : Energy X)
    (hb : 2*radius (outside (env F) (env G)) (center R S) E K ≤ b) (hg : u+v+1 ≤ g) :
    Splittable H w b g P i :=
  ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    _,_,_,_,_,_,E,K,hl,hr,hk,h.view hp hw,hb,hg⟩


end JointAreaLaws.Conditioning
