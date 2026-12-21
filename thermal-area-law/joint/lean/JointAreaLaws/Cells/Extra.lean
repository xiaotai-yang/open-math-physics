import JointAreaLaws.Cells.Supply

/-! Adding independent auxiliary qubits to a grid, preserving its
shape and every interaction on the old grid. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker

variable {D d k : ℕ} {Λ : Box D d} {X Y I : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]

structure Extra (Λ : Box D d) (I Y : Type) [Fintype I] (k : ℕ) where
  code : Y ≃ (I → Bool)
  loc : I → Λ.Point
  size : ∀ z,Fintype.card {i // loc i = z} ≤ k

namespace Extra
variable (L : Extra Λ I Y k) (e : X ≃ Λ.Config)

abbrev Qubits (z : Λ.Point) := {i // L.loc i = z}
abbrev Word (z : Λ.Point) := Fin (Λ.spin z + 1) × (L.Qubits z → Bool)

def grid : Box D (d * 2^k) where
  side := Λ.side
  spin z := Fintype.card (L.Word z) - 1
  bound z := by
    rw [Nat.sub_add_cancel (show 1 ≤ Fintype.card (L.Word z) from Fintype.card_pos),
      Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    exact Nat.mul_le_mul (Λ.bound _) (Nat.pow_le_pow_right (by decide) (L.size _))

def label (z : Λ.Point) : L.Word z ≃ Fin (L.grid.spin z + 1) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel (show 1 ≤ Fintype.card (L.Word z)
    from Fintype.card_pos)).symm

def join : X × Y ≃ L.grid.Config where
  toFun w z := L.label z (e w.1 z,fun i => L.code w.2 i.val)
  invFun c := (e.symm (fun z => ((L.label z).symm (c z)).1),L.code.symm
    (fun i => ((L.label (L.loc i)).symm (c (L.loc i))).2 ⟨i,rfl⟩))
  left_inv w := by simp
  right_inv c := by
    funext z
    apply (L.label z).symm.injective
    rw [Equiv.symm_apply_apply]
    simp only [apply_symm_apply]
    refine Prod.ext rfl (funext fun i => ?_)
    obtain ⟨i,hi⟩ := i;subst z;rfl

def agrees (A : Λ.Region) (x y : Y) := ∀ i,L.loc i ∈ A → L.code x i = L.code y i

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem agree (A : Λ.Region) (x y : X × Y) :
    L.grid.Agree A (L.join e x) (L.join e y) ↔ Λ.Agree A (e x.1) (e y.1) ∧
      L.agrees A x.2 y.2 := by
  constructor
  · intro h
    refine ⟨fun z hz => congrArg Prod.fst ((L.label z).injective (h z hz)),fun i hi => ?_⟩
    exact congrFun (congrArg Prod.snd ((L.label _).injective (h _ hi))) ⟨i,rfl⟩
  rintro ⟨hx,hy⟩ z hz
  exact congrArg (L.label _) (Prod.ext (hx z hz) (funext fun i => hy i.val (by rw [i.property];exact hz)))

omit [Fintype Y] [DecidableEq Y] [DecidableEq I] in
theorem same (A : Λ.Region) {x y : Y} (h : L.agrees Aᶜ x y) : x = y ↔ L.agrees A x y := by
  refine ⟨fun he _ _ => by rw [he],fun hk => L.code.injective ?_⟩
  funext i
  by_cases hi : L.loc i ∈ A
  · exact hk i hi
  exact h i (mem_compl.mpr hi)

variable {e}

theorem old {A : Λ.Region} {M : Op X} (h : Acts e A M) :
    Acts (L.join e) A (leftOp X Y M) := by
  apply by_entry
  · intro x y u v hx hy hx' hy'
    rw [L.agree] at hx hy hx' hy'
    have he : x.2 = y.2 ↔ u.2 = v.2 := by
      rw [L.same A hx'.2,L.same A hy'.2]
      constructor
      · intro g i hi;rw [← hx.2 i hi,← hy.2 i hi,g i hi]
      intro g i hi;rw [hx.2 i hi,hy.2 i hi,g i hi]
    rw [left_eq,kroneckerMap_apply,kroneckerMap_apply,h.stable hx.1 hy.1 hx'.1 hy'.1]
    simp only [one_apply,he]
  intro x y hn
  rw [L.agree] at hn
  rw [left_eq,kroneckerMap_apply]
  by_cases hxy : x.2 = y.2
  · rw [h.zero_off (fun k => hn ⟨k,fun i _ => by rw [hxy]⟩),zero_mul]
  rw [one_apply_ne hxy,mul_zero]

theorem extend {M : Op X} {f : Λ.Point → ℝ} (h : Supply e M f) :
    Supply (L.join e) (leftOp X Y M) f := by
  obtain ⟨T,rfl,hh,ha,hr,hb⟩ := h
  refine ⟨fun A => leftOp X Y (T A),map_sum _ _ _,fun A => embed_hermitian _ (hh _),
    fun A => L.old (ha A),?_,?_⟩
  · intro A hg
    exact hr A fun he => hg (by simp only [he,map_zero])
  intro z
  exact (sum_le_sum (fun A _ => embed_norm (leftOp X Y) (T A))).trans (hb z)

end Extra
end JointAreaLaws.Cells
