import JointAreaLaws.Thermal

/-!
Build a product majorant whose logarithm acts *only on the exteriors*.
Each fixed-layer block has its own balanced factorization. The zero left
summands complete each right matrix unit to an identity in the right Gram.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs CkgGap Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

variable {ι κ ω : Type} [Fintype ι] [Fintype κ] [Fintype ω]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ω]

def sectionAt (X : Op ((ι × κ) × ω)) (a b : ω) : Op (ι × κ) :=
  Matrix.of fun i j => X (i,a) (j,b)

def sectionCost (X : Op ((ι × κ) × ω)) :=
  ∑ a, ∑ b, schmidtSum (sectionAt X a b)

theorem complete_unit (a b : ω) :
    (Matrix.single a b (1:ℂ))ᴴ * Matrix.single a b 1 +
    (1-Matrix.single b b (1:ℂ))ᴴ * (1-Matrix.single b b (1:ℂ)) = 1 := by
  simp only [conjTranspose_sub,conjTranspose_one,conjTranspose_single,star_one,
    Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,single_mul_single_same]
  abel

theorem block_grams (X : Op ((ι × κ) × ω)) :
    ∃ (α : Type) (_ : Fintype α) (L : α → Op ι) (R : α → Op (κ × ω)) (Q : Op κ),
      X.submatrix (Equiv.prodAssoc ι κ ω).symm (Equiv.prodAssoc ι κ ω).symm =
        ∑ i, L i ⊗ₖ R i ∧ rightGram R = matKron Q (1:Op ω) ∧
      (leftGram L).trace.re = sectionCost X ∧ Q.trace.re = sectionCost X := by
  choose L R he hl hr using fun a b => balanced (sectionAt X a b)
  let I := ω × ω × (ι × ι)
  let P (i : I) := L i.1 i.2.1 i.2.2
  let Q (i : I) := R i.1 i.2.1 i.2.2
  let A (i : I) := matKron (Q i) (Matrix.single i.1 i.2.1 1)
  let B (i : I) := matKron (Q i) (1-Matrix.single i.2.1 i.2.1 1)
  refine ⟨I ⊕ I,inferInstance, Sum.elim P (fun _ => 0),Sum.elim A B,rightGram Q,?_,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,zero_kronecker,sum_const_zero,add_zero]
    ext ⟨i,j,a⟩ ⟨k,l,b⟩
    change sectionAt X a b (i,j) (k,l) = _
    rw [he a b]
    unfold I P A Q
    simp [Fintype.sum_prod_type,Matrix.sum_apply,kroneckerMap_apply,matKron,
      Matrix.single_apply,ite_and,mul_ite]
  · rw [rightGram,Fintype.sum_sum_type,← sum_add_distrib]
    have e (i : I) : (A i)ᴴ * A i + (B i)ᴴ * B i =
        matKron ((Q i)ᴴ * Q i) (1:Op ω) := by
      unfold A B
      rw [matKron_conjTranspose,matKron_conjTranspose,matKron_mul,matKron_mul]
      conv_rhs => rw [← complete_unit i.1 i.2.1]
      ext a b
      simp only [matKron, Matrix.add_apply, mul_add]
    simp only [Sum.elim_inl,Sum.elim_inr,e]
    ext a b
    simp [rightGram,matKron,Matrix.sum_apply,Finset.sum_mul]
  · rw [leftGram,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,Matrix.zero_mul,sum_const_zero,add_zero]
    unfold I P
    rw [Fintype.sum_prod_type,trace_sum,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun b _ => hl a b
  · unfold rightGram I Q
    rw [Fintype.sum_prod_type,trace_sum,Complex.re_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type,trace_sum,Complex.re_sum]
    exact sum_congr rfl fun b _ => hr a b

theorem log_eye :
    hermFn (PosDef.one (n := ω) (R := ℂ)).1 Real.log = 0 := by
  let h : (1:Op ω).IsHermitian := PosDef.one.1
  have e := hermFn_eq_of_unitary_diag h (one_mem (unitaryGroup ω ℂ)) (fun _ => 1)
    (by simp) Real.log
  simpa using e

theorem log_unlayered [Nonempty ι] [Nonempty κ] [Nonempty ω]
    (σ : State ((ι × κ) × ω)) (hs : σ.Faithful) :
    ∃ (P : Op ι) (Q : Op κ) (hp : P.PosDef) (hq : Q.PosDef),
      σ.eval log ≤ matKron (matKron (hermFn hp.1 log) (1:Op κ) +
        matKron (1:Op ι) (hermFn hq.1 log)) (1:Op ω) ∧
      P.trace.re = sectionCost (σ.eval sqrt) ∧ Q.trace.re = sectionCost (σ.eval sqrt) := by
  let e := (Equiv.prodAssoc ι κ ω).symm
  let τ := σ.relabel e
  have ht : τ.Faithful := fun i => hs (e i)
  have hx : (τ.eval sqrt).PosDef := by rw [spectral_eval]; exact pd_root (pd_state ht)
  obtain ⟨α,inst,L,R,Q,hx',he,hl,hr⟩ := block_grams (σ.eval sqrt)
  have h : τ.eval sqrt = ∑ i,L i ⊗ₖ R i := (σ.relabel_eval e sqrt).trans hx'
  obtain ⟨hp,hq,hb⟩ := product_domination hx L R h
  have hq' := hq
  rw [he] at hq'
  have hQ := pd_of_lift_left hq'
  refine ⟨_,_,hp,hQ,?_,hl,hr⟩
  have ho := log_product_bound (pd_state ht) hp hq hb
  rw [show τ.eval log = _ from σ.relabel_eval e log,
    hermFn_congr _ hq'.1 he log,matKron_hermFn_log hQ (PosDef.one (n := ω)),
    log_eye] at ho
  have hz : matKron (1:Op κ) (0:Op ω) = 0 := by ext; simp [matKron]
  rw [hz,add_zero] at ho
  apply Matrix.le_iff.mpr
  have hh := (Matrix.le_iff.mp ho).submatrix e.symm
  simp only [submatrix_sub,submatrix_add,Pi.add_apply,Pi.sub_apply,submatrix_submatrix,
    Equiv.self_comp_symm,submatrix_id_id] at hh
  convert hh using 2
  ext ⟨⟨i,j⟩,a⟩ ⟨⟨i',j'⟩,a'⟩
  simp only [submatrix_apply,Matrix.add_apply,e,Equiv.symm_symm,Equiv.prodAssoc_apply,
    matKron,one_apply,Prod.mk.injEq,ite_and,mul_ite,ite_mul,mul_one,one_mul,mul_zero,zero_mul]
  split_ifs <;> simp only [add_zero,zero_add]

end JointAreaLaws
