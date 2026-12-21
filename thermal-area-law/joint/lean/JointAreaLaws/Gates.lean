import JointAreaLaws.Algebra

/-!
From bounded-support operators to products of one-site unitaries.
The proof splits a matrix unit as half the difference of a permutation
and a signed permutation. This works for every local dimension.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Finset
open scoped Kronecker Matrix.Norms.L2Operator

theorem signed_pair {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∃ U V : Op ι, U ∈ unitary (Op ι) ∧ V ∈ unitary (Op ι) ∧
      Matrix.single i j (1:ℂ) + Matrix.single i j 1 = U - V := by
  let e := Equiv.swap i j
  let U := (1 : Op ι).submatrix id e
  have hu : U ∈ unitary (Op ι) := by
    rw [← show unitaryGroup ι ℂ = unitary (Op ι) from rfl,mem_unitaryGroup_iff,
      star_eq_conjTranspose]
    unfold U
    rw [conjTranspose_submatrix,conjTranspose_one,submatrix_mul_equiv,one_mul]
    rfl
  let P : Op ι := Matrix.single i i 1
  have hp : P*P = P := by simp [P]
  have he : P*U = Matrix.single i j 1 := by
    ext a b
    by_cases h : a = i
    · subst a
      rw [Matrix.single_mul_apply_same]
      have he : i = e b ↔ b = j := by
        rw [← e.symm_apply_eq]
        simp [e,eq_comm]
      simp [U,one_apply,he,single_apply,eq_comm]
    · unfold P
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h]
      simp [Ne.symm h]
  have hd : 1 - (P+P) ∈ unitary (Op ι) := by
    rw [← show unitaryGroup ι ℂ = unitary (Op ι) from rfl,mem_unitaryGroup_iff,
      star_eq_conjTranspose,conjTranspose_sub,conjTranspose_one,conjTranspose_add,
      show Pᴴ = P by simp [P]]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,mul_one,one_mul,hp]
    abel
  exact ⟨U,_,hu,mul_mem hd hu,by rw [Matrix.sub_mul,one_mul,Matrix.add_mul,he]; abel⟩

namespace Box
variable {D d : ℕ} {Λ : Box D d} {A B Y : Λ.Region}

theorem lift_right_partition (h : A ∪ B = Y) (dis : Disjoint A B) (R : Op (Λ.Basis B)) :
    Λ.lift Y (((1 : Op (Λ.Basis A)) ⊗ₖ R).submatrix
      (Λ.partition h dis).symm (Λ.partition h dis).symm) = Λ.lift B R := by
  have h' : B ∪ A = Y := (union_comm _ _).trans h
  rw [← Λ.lift_partition h' dis.symm R]
  congr 1
  ext i j
  rw [submatrix_apply,submatrix_apply,kroneckerMap_apply,kroneckerMap_apply,mul_comm]
  rfl

theorem lift_pair (h : A ∪ B = Y) (dis : Disjoint A B)
    (L : Op (Λ.Basis A)) (R : Op (Λ.Basis B)) :
    Λ.lift A L * Λ.lift B R =
      Λ.lift Y ((L ⊗ₖ R).submatrix (Λ.partition h dis).symm (Λ.partition h dis).symm) := by
  rw [← Λ.lift_partition h dis L, ← lift_right_partition h dis R]
  change Λ.alg Y _ * Λ.alg Y _ = Λ.alg Y _
  rw [← map_mul,submatrix_mul_equiv,← mul_kronecker_mul,mul_one,one_mul]

theorem unit_pair (h : A ∪ B = Y) (dis : Disjoint A B) (a b : Λ.Basis Y) :
    let x := (Λ.partition h dis).symm a
    let y := (Λ.partition h dis).symm b
    Λ.lift Y (Matrix.single a b 1) =
      Λ.lift A (Matrix.single x.1 y.1 1) * Λ.lift B (Matrix.single x.2 y.2 1) := by
  intro x y
  rw [lift_pair h dis, single_kronecker_single,one_mul]
  congr 1
  ext i j
  change _ = Matrix.single ((Λ.partition h dis).symm a) ((Λ.partition h dis).symm b)
    (1:ℂ) ((Λ.partition h dis).symm i) ((Λ.partition h dis).symm j)
  simp [single_apply]

inductive Circuit (Λ : Box D d) (S : Λ.Region) : ℕ → Op Λ.Config → Prop
  | one : Circuit Λ S 0 1
  | cons {i U n V} : i ∈ S → Λ.Gate i U → Circuit Λ S n V → Circuit Λ S (n+1) (U*V)

theorem Circuit.unit {n : ℕ} {P : Op Λ.Config} (h : Λ.Circuit A n P) :
    P ∈ unitary (Op Λ.Config) := by
  induction h with
  | one => exact one_mem _
  | cons _ hg _ ih => exact mul_mem hg.unit ih

theorem Circuit.localOp {n : ℕ} {P : Op Λ.Config} (h : Λ.Circuit A n P) : Λ.Supported A P := by
  induction h with
  | one => exact Supported.one _
  | cons hi hg _ ih => exact (hg.localOp.mono_singleton hi).mul ih

theorem two_gates (i : Λ.Point) (a b : Λ.Basis {i}) :
    ∃ U V, Λ.Gate i U ∧ Λ.Gate i V ∧
      Λ.lift {i} (Matrix.single a b 1) + Λ.lift {i} (Matrix.single a b 1) = U - V := by
  obtain ⟨U,V,hu,hv,e⟩ := signed_pair a b
  have lift_unitary (W : Op (Λ.Basis {i})) (hw : W ∈ unitary _) :
      Λ.Gate i (Λ.alg {i} W) := by
    refine ⟨⟨W,rfl⟩,?_⟩
    rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul, hw.1,hw.2,map_one]
    exact ⟨rfl,rfl⟩
  refine ⟨_,_,lift_unitary U hu,lift_unitary V hv,?_⟩
  simpa only [map_add,map_sub] using congrArg (Λ.alg {i}) e

/-- Unit-matrix words are contractions against every test bounded on
unitary circuits of the given length. -/
theorem unit_test (h : A ⊆ Y) (a b : Λ.Basis A) (f : Op Λ.Config →ₗ[ℂ] ℂ)
    {K : ℝ} (hf : ∀ P, Λ.Circuit Y A.card P → ‖f P‖ ≤ K) :
    ‖f (Λ.lift A (Matrix.single a b 1))‖ ≤ K := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have he : Matrix.single a b (1 : ℂ) = 1 := by
      ext i j
      have ha : a = i := Subsingleton.elim _ _
      have hb : b = j := Subsingleton.elim _ _
      simp [ha,hb,Matrix.one_apply,Subsingleton.elim i j]
    rw [he, show Λ.lift ∅ 1 = 1 from map_one (Λ.alg ∅)]
    exact hf _ (Circuit.one)
  | @insert i s hi ih =>
    have e : ({i} : Λ.Region) ∪ s = insert i s := singleton_union _ _
    have d' : Disjoint ({i} : Λ.Region) s := disjoint_singleton_left.mpr hi
    let x := (Λ.partition e d').symm a
    let y := (Λ.partition e d').symm b
    have hs : s ⊆ Y := fun j hj => h (mem_insert_of_mem hj)
    have hi' : i ∈ Y := h (mem_insert_self _ _)
    let T := Λ.lift s (Matrix.single x.2 y.2 1)
    have k (U) (hu : Λ.Gate i U) : ‖f (U*T)‖ ≤ K := by
      apply ih hs x.2 y.2 (f.comp (LinearMap.mulLeft ℂ U))
      intro P hp
      rw [card_insert_of_notMem hi] at hf
      exact hf _ (hp.cons hi' hu)
    obtain ⟨U,V,hu,hv,he⟩ := two_gates i x.1 y.1
    rw [unit_pair e d']
    let L := Λ.lift {i} (Matrix.single x.1 y.1 1)
    have hh : f (L*T) + f (L*T) = f (U*T) - f (V*T) := by
      rw [← map_add,← Matrix.add_mul,show L+L = U-V from he,Matrix.sub_mul,map_sub]
    have hn := (norm_sub_le (f (U*T)) (f (V*T))).trans (add_le_add (k U hu) (k V hv))
    rw [← hh,← two_mul,norm_mul,Complex.norm_ofNat] at hn
    change ‖f (L*T)‖ ≤ K
    linarith

theorem local_test {X : Op Λ.Config} (hs : Λ.Supported A X) (f : Op Λ.Config →ₗ[ℂ] ℂ)
    {K : ℝ} (_hk : 0 ≤ K) (hf : ∀ P, Λ.Circuit A A.card P → ‖f P‖ ≤ K) :
    ‖f X‖ ≤ Fintype.card (Λ.Basis A × Λ.Basis A) * ‖X‖ * K := by
  obtain ⟨L,h,e⟩ := supported_expansion hs
  conv_lhs => rw [e,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Λ.Basis A × Λ.Basis A, ‖X‖*K := by
      refine sum_le_sum fun p _ => ?_
      rw [map_smul,smul_eq_mul,norm_mul]
      exact mul_le_mul (h _ _) (unit_test (Subset.refl _) _ _ _ hf) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end Box
end JointAreaLaws
