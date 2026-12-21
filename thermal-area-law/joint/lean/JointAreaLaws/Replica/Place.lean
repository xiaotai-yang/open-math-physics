import JointAreaLaws.Replica.Pair

/-! A moved replica pays the split energy. A fixed replica retains the entire shared Hamiltonian. -/
noncomputable section
namespace JointAreaLaws.Replica
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open scoped ComplexOrder MatrixOrder
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {i j : I}
  {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
  (M : Op (Space X Y W)) (σ : Perm I)

theorem here (hi : σ i = i) :
    renameOp (twist X Y W σ) (oneFactor i M) = oneFactor i M := by
  ext x y
  have he : (∀ t,t ≠ i → x t = y t) ↔
      (∀ t,t ≠ i → (x t).1.1 = (y t).1.1 ∧ (x t).2 = (y t).2) ∧
      (∀ t,t ≠ i → (x t).1.2 = (y t).1.2) := by
    constructor
    · intro h
      exact ⟨fun t ht => by rw [h _ ht];simp,fun t ht => by rw [h _ ht]⟩
    exact fun h t ht => Prod.ext (Prod.ext (h.1 t ht).1 (h.2 t ht)) (h.1 t ht).2
  simp only [twist_entry,hi,Decode.factor_entry,he]

theorem moved (h : σ i ≠ i) :
    renameOp (twist X Y W σ) (oneFactor i M) =
      both _ h (renameOp (sw X Y W) (leftOp _ _ M)) := by
  ext x y
  let U (p : I → Space X Y W) := (((p i).1.1,(p (σ i)).1.2),(p i).2)
  let V (p : I → Space X Y W) := (((p (σ i)).1.1,(p i).1.2),(p (σ i)).2)
  have he :
      ((∀ t,t ≠ i → (x t).1.1 = (y t).1.1 ∧ (x t).2 = (y t).2) ∧
        (∀ t,t ≠ σ i → (x t).1.2 = (y t).1.2)) ↔
      (∀ t,t ≠ i → t ≠ σ i → x t = y t) ∧ V x = V y := by
    constructor
    · rintro ⟨g,k⟩
      exact ⟨fun t ht hs => Prod.ext (Prod.ext (g t ht).1 (k t hs)) (g t ht).2,
        Prod.ext (Prod.ext (g _ h).1 (k _ h.symm)) (g _ h).2⟩
    rintro ⟨g,k⟩
    simp only [V,Prod.mk.injEq] at k
    constructor
    · intro t ht
      by_cases hs : t = σ i
      · subst t;exact ⟨k.1.1,k.2⟩
      rw [g t ht hs];simp
    intro t ht
    by_cases hs : t = i
    · subst t;exact k.1.2
    rw [g t hs ht]
  have hr : renameOp (sw X Y W) (leftOp _ _ M) (x i,x (σ i)) (y i,y (σ i)) =
      M (U x) (U y) * (1:Op (Space X Y W)) (V x) (V y) := rfl
  simp only [twist_entry,he,both_entry,hr,one_apply,ite_and,mul_ite,mul_one,mul_zero]
  rfl

variable (A B : Op (X × Y))

def shared := leftOp _ (Layer W) (A+B) + M

def separate :=
  leftOp _ (Space X Y W) (leftOp _ (Layer W) A) +
  Cells.rightOp (Space X Y W) _ (leftOp _ (Layer W) B) +
  renameOp (sw X Y W) (leftOp _ _ M)

def stage (i : I) :=
  oneFactor i (leftOp _ (Layer W) A) +
  oneFactor (σ.symm i) (leftOp _ (Layer W) B) +
  renameOp (twist X Y W σ.symm) (oneFactor i M)

theorem still (h : σ i = i) :
    stage M σ A B i = oneFactor i (shared M A B) := by
  have hi : σ.symm i = i := σ.symm_apply_eq.mpr h.symm
  rw [stage,hi,here _ _ hi,shared]
  simp only [single_map,map_add]

theorem apart (h : σ i ≠ i) :
    ∃ hj : σ.symm i ≠ i,stage M σ A B i = both _ hj (separate M A B) := by
  have hj : σ.symm i ≠ i := fun he => h (σ.symm_apply_eq.mp he).symm
  refine ⟨hj,?_⟩
  rw [stage,separate,map_add,map_add,picked_left,picked_right,moved _ _ hj]

theorem generator_sum {H : Energy (X × Y)} (hH : H.mat = A+B) :
    generator H M σ = ∑ i,stage M σ A B i := by
  rw [generator]
  simp only [repeated,stage,hH,single_map,map_add,sum_add_distrib,map_sum]
  rw [Equiv.sum_comp σ.symm (fun i => onFactor (funSplitAt i _) (leftOp _ (Layer W) B))]

theorem gen_one {H : Energy (X × Y)} (hH : H.mat = A+B) :
    generator H M (1:Perm I) = repeated I (shared M A B) := by
  rw [generator_sum _ _ _ _ hH,repeated]
  exact sum_congr rfl fun _ _ => still _ _ _ _ rfl

theorem gen_herm (H : Energy (X × Y)) (hm : M.IsHermitian) :
    (generator H M σ).IsHermitian :=
  (copies_herm _ (embed_hermitian _ H.hermitian)).add (embed_hermitian _ (copies_herm _ hm))

theorem gen_le {H : Energy (X × Y)} (hH : H.mat = A+B) (E : Energy (Space X Y W))
    (hE : E.mat = shared M A B) {a : ℝ} (h : (a:ℂ) • (1:Op _) ≤ separate M A B) :
    base E a σ ≤ generator H M σ := by
  rw [generator_sum _ _ _ _ hH,base]
  apply sum_le_sum
  intro i _
  split
  · rename_i hi;rw [still _ _ _ _ hi,hE]
  rename_i hi
  obtain ⟨hj,he⟩ := apart M σ A B hi
  rw [he]
  have ht := onFactor_psd (pick (Space X Y W) hj) (Matrix.le_iff.mp h)
  rw [map_sub,map_smul,map_one] at ht
  exact Matrix.le_iff.mpr ht

theorem base_positive (E : Energy (Space X Y W)) (hE : 0 ≤ E.mat) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ base E a σ := by
  apply sum_nonneg
  intro i _
  split
  · rw [single_map];exact (onFactor_psd _ hE.posSemidef).nonneg
  exact (posSemidef_smul_nonneg PosSemidef.one ha).nonneg


end JointAreaLaws.Replica
