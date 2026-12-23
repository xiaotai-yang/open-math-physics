import GibbsDepth.Registers
import GibbsDepth.Support
import GibbsDepth.CorrelationTests
import Gibbs.Quantum.TestBound

/-!
# Channels and measurements on some of the registers

Continuation of `GibbsDepth.Registers`.

* `chan D K` is the map with Kraus matrices `K a` on the registers in `D` and the identity elsewhere. All
  results assume `∑ a, (K a)ᴴ * K a = 1`. Outputs are densities (`isDensity_chan`), reductions to regions
  off `D` do not change (`marg_chan_of_disjoint`), the trace norm contracts (`trNorm_chan_le`), and data
  processing holds at either end (`cmi_chan_le`, `cmi_chan_le_right`, `mi_chan_le`). A unitary inside or
  off a region preserves its entropy (`H_unitary`).
* `outcomeProb D M a ρ` and `outcomeState D M a ρ` describe the outcomes of a measurement. The mean
  conditional mutual information does not increase (`sum_outcomeProb_mul_cmi_le`).
* `record i r D M` measures `D` and writes the letter `r a` into the register `i`. The record is classical,
  conditioning on it gives the outcomes (`cmi_record_eq_sum`), and the information it gains is subtracted
  from what is left (`cmi_record_add_le`).
* `extend φ w₀ τ` adds registers in fixed basis states to a state `τ`.
* `traceDefect ρ A C = ‖ρ_{AC} - ρ_A ⊗ ρ_C‖₁`. Pinsker's inequality is `traceDefect_sq_le`, and
  `mi_le_of_traceDefect` is a converse. `sum_probOn_mul_traceDefect_le` and `cmi_le_of_sum_traceDefect`
  are the versions for averages over classical registers.
* `place_eq_embed`, `defect_pair` and `sum_defect_blockOn` relate these notions to `GibbsDepth.Support` and
  `GibbsDepth.CorrelationTests`.
-/

noncomputable section
open Matrix Finset CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

namespace GibbsDepth

/-! ### Technical lemmas -/

namespace Registers

section Kraus
variable {P X Y κ : Type*} [Fintype P] [Fintype X] [Fintype Y] [Fintype κ] [DecidableEq X]
  [DecidableEq Y]

omit [Fintype P] [DecidableEq X] in
theorem kron_conj_apply (V : Matrix P X ℂ) (M : Matrix (X × Y) (X × Y) ℂ) (p q : P) (y y' : Y) :
    ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) (p, y) (q, y') =
      ∑ u, ∑ v, V p u * M (u, y) (v, y') * star (V q v) := by
  have h1 : ∀ v z, ((V ⊗ₖ (1 : Matrix Y Y ℂ)) * M) (p, y) (v, z) = ∑ u, V p u * M (u, y) (v, z) := by
    intro v z
    rw [mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single y (fun w _ hw => by simp [one_apply_ne hw.symm]) (by simp)]
    simp
  rw [mul_apply, Fintype.sum_prod_type]
  rw [sum_comm (s := univ (α := X)) (t := univ (α := X))]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single y' (fun w _ hw => by simp [one_apply_ne hw.symm]) (by simp), h1, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  simp

/-- The rows of all Kraus operators, as one matrix. It is an isometry for a channel. -/
def stack (L : κ → Matrix P X ℂ) : Matrix (κ × P) X ℂ := of fun p x => L p.1 p.2 x

omit [Fintype X] [DecidableEq X] in
theorem stack_conjTranspose_mul (L L' : κ → Matrix P X ℂ) :
    (stack L)ᴴ * stack L' = ∑ a, (L a)ᴴ * L' a := by
  ext x x'
  simp [stack, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- A channel on the conditioner does not decrease a conditional entropy (type level). -/
theorem ent_kraus_le [DecidableEq P] [DecidableEq κ] {L : κ → Matrix P X ℂ}
    (hL : ∑ a, (L a)ᴴ * L a = 1) {M : Matrix (X × Y) (X × Y) ℂ} (hM : M.PosSemidef)
    {M' : Matrix (P × Y) (P × Y) ℂ}
    (hM' : M' = ∑ a, (L a ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (L a ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) :
    Reg.ent M + Reg.ent (matPtrace2 M') ≤ Reg.ent (matPtrace2 M) + Reg.ent M' := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h0 : M' = 0 := by
      subst hM'
      exact sum_eq_zero fun a _ => by
        rw [Subsingleton.elim M 0, Matrix.mul_zero, Matrix.zero_mul]
    have h1 : matPtrace2 M' = 0 := by rw [h0]; ext; simp [matPtrace2]
    rw [h1, h0, Reg.ent_zero, Reg.ent_zero, Reg.ent_of_isEmpty, Reg.ent_of_isEmpty]
  rcases isEmpty_or_nonempty Y with hY | hY
  · have h0 : ∀ Q : Matrix (X × Y) (X × Y) ℂ, matPtrace2 Q = 0 := fun Q => by ext; simp [matPtrace2]
    have h1 : ∀ Q : Matrix (P × Y) (P × Y) ℂ, matPtrace2 Q = 0 := fun Q => by ext; simp [matPtrace2]
    simp [h0, h1, Reg.ent_of_isEmpty]
  haveI : Nonempty κ := by
    by_contra hκ
    rw [not_nonempty_iff] at hκ
    rw [univ_eq_empty, sum_empty] at hL
    exact zero_ne_one hL
  haveI : Nonempty P := by
    by_contra hP
    rw [not_nonempty_iff] at hP
    rw [sum_eq_zero fun a _ => by rw [Subsingleton.elim (L a) 0, Matrix.mul_zero]] at hL
    exact zero_ne_one hL
  have hV : (stack L)ᴴ * stack L = 1 := (stack_conjTranspose_mul L L).trans hL
  have hW : (stack L ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (stack L ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hV, conjTranspose_one, Matrix.one_mul,
      one_kronecker_one]
  have h := Reg.ent_ssa (hM.mul_mul_conjTranspose_same (stack L ⊗ₖ (1 : Matrix Y Y ℂ)))
  have h2 : matPtrace2 ((stack L ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (stack L ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) =
      stack L * matPtrace2 M * (stack L)ᴴ := by
    ext p q
    have e : ∀ u v, ∑ y, stack L p u * M (u, y) (v, y) * star (stack L q v) =
        stack L p u * matPtrace2 M u v * star (stack L q v) := fun u v => by
      rw [matPtrace2, mul_sum, sum_mul]
    rw [mul_apply, matPtrace2]
    simp only [kron_conj_apply]
    rw [sum_comm, sum_congr rfl fun u _ => sum_comm]
    simp only [e, mul_apply, sum_mul, conjTranspose_apply]
    exact sum_comm
  have h3 : matPtrace1 (matPtrace2
      ((stack L ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (stack L ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)) = matPtrace2 M' := by
    subst hM'
    ext x x'
    simp only [matPtrace1, matPtrace2, kron_conj_apply, Matrix.sum_apply]
    rw [sum_comm]
    rfl
  have h4 : matPtrace1 (matReindex (Equiv.prodAssoc κ P Y).symm
      ((stack L ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (stack L ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)) = M' := by
    subst hM'
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [matPtrace1, matReindex, of_apply, Equiv.prodAssoc_symm_apply, kron_conj_apply,
      Matrix.sum_apply]
    rfl
  rw [Reg.ent_isometry hW, h3, h4, h2, Reg.ent_isometry hV] at h
  exact h

/-- The version of `ent_kraus_le` in which the outcome of the measurement is kept. -/
theorem ent_instrument_le [DecidableEq κ] {L : κ → Matrix X X ℂ} (hL : ∑ a, (L a)ᴴ * L a = 1)
    {M : Matrix (X × Y) (X × Y) ℂ} (hM : M.PosSemidef) {N : κ → Matrix (X × Y) (X × Y) ℂ}
    (hN : ∀ a, N a = (L a ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (L a ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) :
    Reg.ent M - Reg.ent (matPtrace2 M) ≤ ∑ a, (Reg.ent (N a) - Reg.ent (matPtrace2 (N a))) := by
  let L' : κ → Matrix (X × κ) X ℂ := fun a => of fun p x => if p.2 = a then L a p.1 x else 0
  have hL' : ∑ a, (L' a)ᴴ * L' a = 1 := by
    rw [← hL]
    refine sum_congr rfl fun a _ => ?_
    ext x x'
    rw [mul_apply, mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single a (fun b _ hb => by simp [L', hb]) (by simp)]
    simp [L']
  have hpsd : ∀ a, (N a).PosSemidef := fun a => hN a ▸ hM.mul_mul_conjTranspose_same _
  let e : (X × κ) × Y ≃ (X × Y) × κ :=
    ⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩
  have h1 : (blockDiagonal N).submatrix e e =
      ∑ a, (L' a ⊗ₖ (1 : Matrix Y Y ℂ)) * M * (L' a ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
    ext ⟨⟨x, b⟩, y⟩ ⟨⟨x', b'⟩, y'⟩
    rw [submatrix_apply, Matrix.sum_apply]
    change blockDiagonal N ((x, y), b) ((x', y'), b') = _
    rw [blockDiagonal_apply]
    simp only [kron_conj_apply]
    split_ifs with h
    · change b = b' at h
      subst h
      rw [sum_eq_single b (fun a _ ha => by simp [L', ha.symm]) (by simp), hN, kron_conj_apply]
      simp [L']
    · change b ≠ b' at h
      refine (sum_eq_zero fun a _ => ?_).symm
      by_cases hb : b = a
      · have hb' : b' ≠ a := fun h' => h (hb.trans h'.symm)
        simp [L', hb']
      · simp [L', hb]
  have h2 : matPtrace2 ((blockDiagonal N).submatrix e e) = blockDiagonal fun a => matPtrace2 (N a) := by
    ext ⟨x, b⟩ ⟨x', b'⟩
    rw [blockDiagonal_apply]
    change ∑ y, blockDiagonal N ((x, y), b) ((x', y), b') = _
    simp only [blockDiagonal_apply]
    split_ifs
    · rfl
    · exact sum_const_zero
  have h := ent_kraus_le hL' hM h1
  rw [h2, Reg.ent_submatrix, Reg.ent_blockDiagonal hpsd,
    Reg.ent_blockDiagonal fun a => posSemidef_matPtrace2 (hpsd a)] at h
  rw [sum_sub_distrib]
  linarith

theorem amp_submatrix {W : Type*} [Fintype W] [DecidableEq W] (e : X × Y ≃ W) (M : Matrix X X ℂ) :
    (amp e M).submatrix e e = M ⊗ₖ (1 : Matrix Y Y ℂ) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [submatrix_apply, amp_apply, kroneckerMap_apply, one_apply]
  split_ifs <;> simp

/-- The adjoint of a channel maps unitaries to contractions. -/
theorem opNorm_sum_conj_le [DecidableEq P] [DecidableEq κ] {L : κ → Matrix P X ℂ}
    (hL : ∑ a, (L a)ᴴ * L a = 1) {U : Matrix P P ℂ} (hU : U ∈ unitary (Matrix P P ℂ)) :
    opNorm (∑ a, (L a)ᴴ * U * L a) ≤ 1 := by
  let e := Equiv.prodComm P κ
  have h0 : amp e U * stack L = stack fun a => U * L a := by
    ext ⟨a, p⟩ x
    rw [mul_apply, Fintype.sum_prod_type, sum_eq_single a]
    · refine sum_congr rfl fun q _ => ?_
      rw [show amp e U (a, p) (a, q) = _ from amp_apply e U p q a a, if_pos rfl]
      rfl
    · intro b _ hb
      refine sum_eq_zero fun q _ => ?_
      rw [show amp e U (a, p) (b, q) = _ from amp_apply e U p q a b, if_neg hb.symm, zero_mul]
    · simp
  have h1 : ∑ a, (L a)ᴴ * U * L a = (stack L)ᴴ * amp e U * stack L := by
    rw [Matrix.mul_assoc, h0, stack_conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hV : ‖stack L‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (stack L)
    rw [stack_conjTranspose_mul, hL] at h
    have h1 : ‖(1 : Matrix X X ℂ)‖ ≤ 1 := opNorm_unitary_le (one_mem _)
    nlinarith [norm_nonneg (stack L)]
  have hV' : ‖(stack L)ᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hU' : ‖amp e U‖ ≤ 1 := opNorm_unitary_le (amp_mem_unitary e hU)
  rw [h1]
  calc ‖(stack L)ᴴ * amp e U * stack L‖ ≤ ‖(stack L)ᴴ * amp e U‖ * ‖stack L‖ := l2_opNorm_mul _ _
    _ ≤ ‖(stack L)ᴴ‖ * ‖amp e U‖ * ‖stack L‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 := mul_le_one₀ (mul_le_one₀ hV' (norm_nonneg _) hU') (norm_nonneg _) hV

end Kraus

end Registers

/-! ### Channels on a set of registers -/

namespace Reg
open Registers

section Channels
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {κ : Type*} [Fintype κ] {A B C D S : Finset ι} {i : ι}
  {K : κ → Matrix (Part R D) (Part R D) ℂ} {ρ σ : Matrix (Joint R) (Joint R) ℂ}

/-- The map with Kraus matrices `K a` on the registers in `D`, and the identity on the others. It is
a channel if `∑ a, (K a)ᴴ * K a = 1`. -/
def chan (D : Finset ι) (K : κ → Matrix (Part R D) (Part R D) ℂ) :
    Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Joint R) (Joint R) ℂ where
  toFun ρ := ∑ a, place D (K a) * ρ * (place D (K a))ᴴ
  map_add' ρ σ := by simp only [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sum, RingHom.id_apply]

theorem chan_apply (D : Finset ι) (K : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    chan D K ρ = ∑ a, place D (K a) * ρ * (place D (K a))ᴴ := rfl

theorem chan_posSemidef (h : ρ.PosSemidef) (K : κ → Matrix (Part R D) (Part R D) ℂ) :
    (chan D K ρ).PosSemidef := posSemidef_sum _ fun _ _ => h.mul_mul_conjTranspose_same _

theorem sum_place_conjTranspose_mul (hK : ∑ a, (K a)ᴴ * K a = 1) :
    ∑ a, (place D (K a))ᴴ * place D (K a) = 1 := by
  simp only [← place_conjTranspose, ← map_mul, ← map_sum, hK, map_one]

/-- The adjoint map on observables. -/
theorem trace_chan_mul (K : κ → Matrix (Part R D) (Part R D) ℂ) (ρ X : Matrix (Joint R) (Joint R) ℂ) :
    (chan D K ρ * X).trace = (ρ * ∑ a, (place D (K a))ᴴ * X * place D (K a)).trace := by
  rw [chan_apply, sum_mul, mul_sum, trace_sum, trace_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem trace_chan (hK : ∑ a, (K a)ᴴ * K a = 1) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (chan D K ρ).trace = ρ.trace := by
  have h := trace_chan_mul K ρ 1
  rwa [Matrix.mul_one, sum_congr rfl fun a _ => by rw [Matrix.mul_one],
    sum_place_conjTranspose_mul hK, Matrix.mul_one] at h

/-- A channel maps densities to densities. -/
theorem isDensity_chan (hρ : IsDensity ρ) (hK : ∑ a, (K a)ᴴ * K a = 1) : IsDensity (chan D K ρ) :=
  ⟨chan_posSemidef hρ.psd K, by rw [trace_chan hK, hρ.tr]⟩

/-- A channel does not change the reductions to disjoint regions. -/
theorem marg_chan_of_disjoint (hK : ∑ a, (K a)ᴴ * K a = 1) (h : Disjoint A D)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : marg A (chan D K ρ) = marg A ρ := by
  rw [marg_eq_iff]
  intro X
  rw [trace_chan_mul, trace_marg_mul]
  congr 2
  have e : ∀ a, (place D (K a))ᴴ * place A X * place D (K a) =
      (place D (K a))ᴴ * place D (K a) * place A X := fun a => by
    rw [Matrix.mul_assoc, (place_commute h X (K a)).eq, Matrix.mul_assoc]
  simp only [e, ← sum_mul, sum_place_conjTranspose_mul hK, Matrix.one_mul]

/-- A channel does not change the entropies of disjoint regions. -/
theorem H_chan_of_disjoint (hK : ∑ a, (K a)ᴴ * K a = 1) (h : Disjoint A D)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : H (chan D K ρ) A = H ρ A := by
  rw [H, H, marg_chan_of_disjoint hK h]

/-- The reduction to a region containing `D` is the output of the channel on the reduction. -/
theorem marg_chan (h : D ⊆ A) (K : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (chan D K ρ) = ∑ a, placeSub h (K a) * marg A ρ * (placeSub h (K a))ᴴ := by
  rw [chan_apply, map_sum]
  exact sum_congr rfl fun a _ => marg_place_conj h (K a) ρ

/-- A local operator on `D ⊆ A ⊆ S`, in the coordinates of `A` and `S \ A`. -/
theorem marg_place_submatrix (hD : D ⊆ A) (hA : A ⊆ S) (X : Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (marg S (place D X * ρ * (place D X)ᴴ)).submatrix (join disjoint_sdiff (union_sdiff_of_subset hA))
        (join disjoint_sdiff (union_sdiff_of_subset hA)) =
      (placeSub hD X ⊗ₖ (1 : Matrix (Part R (S \ A)) (Part R (S \ A)) ℂ)) *
        (marg S ρ).submatrix (join disjoint_sdiff (union_sdiff_of_subset hA))
          (join disjoint_sdiff (union_sdiff_of_subset hA)) *
        (placeSub hD X ⊗ₖ (1 : Matrix (Part R (S \ A)) (Part R (S \ A)) ℂ))ᴴ := by
  set e := join (R := R) (disjoint_sdiff (s := A) (t := S)) (union_sdiff_of_subset hA)
  have h1 : marg S (place D X * ρ * (place D X)ᴴ) =
      amp e (placeSub hD X) * marg S ρ * (amp e (placeSub hD X))ᴴ := by
    rw [← place_placeSub hD, marg_place_conj hA]
    rfl
  rw [h1, ← submatrix_mul_equiv _ _ _ e _, ← submatrix_mul_equiv _ _ _ e _, ← conjTranspose_submatrix,
    amp_submatrix]

/-- A channel inside the conditioner `A` does not decrease the conditional entropy of `S \ A` given
`A`. -/
theorem H_sub_le_chan (hρ : IsDensity ρ) (hK : ∑ a, (K a)ᴴ * K a = 1) (hD : D ⊆ A) (hA : A ⊆ S) :
    H ρ S - H ρ A ≤ H (chan D K ρ) S - H (chan D K ρ) A := by
  classical
  have hL : ∑ a, (placeSub hD (K a))ᴴ * placeSub hD (K a) = 1 := by
    simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hK, map_one]
  set e := join (R := R) (disjoint_sdiff (s := A) (t := S)) (union_sdiff_of_subset hA)
  have h := ent_kraus_le hL (((hρ.marg S).psd).submatrix e)
    (M' := (marg S (chan D K ρ)).submatrix e e) ?_
  · rw [matPtrace2_marg, matPtrace2_marg, ent_submatrix, ent_submatrix] at h
    rw [H, H, H, H]
    linarith
  · rw [chan_apply, map_sum]
    ext x x'
    rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    exact sum_congr rfl fun a _ => congrFun (congrFun (marg_place_submatrix hD hA (K a) ρ) x) x'

/-- Data processing: a channel on an end does not increase the conditional mutual information. -/
theorem cmi_chan_le (hρ : IsDensity ρ) (hK : ∑ a, (K a)ᴴ * K a = 1) (hA : D ⊆ A)
    (hC : Disjoint D C) (hB : Disjoint D B) : cmi (chan D K ρ) A C B ≤ cmi ρ A C B := by
  have h := H_sub_le_chan hρ hK (hA.trans (subset_union_left : A ⊆ A ∪ B))
    (subset_union_left : A ∪ B ⊆ A ∪ B ∪ C)
  rw [cmi, cmi, H_chan_of_disjoint hK hB.symm,
    H_chan_of_disjoint hK (disjoint_union_right.mpr ⟨hB, hC⟩).symm]
  linarith

/-- Data processing at the second end. -/
theorem cmi_chan_le_right (hρ : IsDensity ρ) (hK : ∑ a, (K a)ᴴ * K a = 1) (hC : D ⊆ C)
    (hA : Disjoint D A) (hB : Disjoint D B) : cmi (chan D K ρ) A C B ≤ cmi ρ A C B := by
  rw [cmi_comm _ A, cmi_comm _ A]
  exact cmi_chan_le hρ hK hC hA hB

/-- Data processing for the mutual information. -/
theorem mi_chan_le (hρ : IsDensity ρ) (hK : ∑ a, (K a)ᴴ * K a = 1) (hA : D ⊆ A)
    (hC : Disjoint D C) : mi (chan D K ρ) A C ≤ mi ρ A C := by
  rw [mi_eq_cmi hρ, mi_eq_cmi (isDensity_chan hρ hK)]
  exact cmi_chan_le hρ hK hA hC (disjoint_empty_right D)

/-- Data processing for the mutual information at the second end. -/
theorem mi_chan_le_right (hρ : IsDensity ρ) (hK : ∑ a, (K a)ᴴ * K a = 1) (hC : D ⊆ C)
    (hA : Disjoint D A) : mi (chan D K ρ) A C ≤ mi ρ A C := by
  rw [mi_comm _ A, mi_comm _ A]
  exact mi_chan_le hρ hK hC hA

/-- Channels do not increase the trace norm. -/
theorem trNorm_chan_le (hK : ∑ a, (K a)ᴴ * K a = 1) (M : Matrix (Joint R) (Joint R) ℂ) :
    trNorm (chan D K M) ≤ trNorm M := by
  classical
  refine trNorm_le_of_forall_unitary fun U hU => ?_
  rw [trace_mul_comm, trace_chan_mul, trace_mul_comm]
  refine (norm_trace_mul_le_opNorm_mul_trNorm _ _).trans ?_
  exact mul_le_of_le_one_left (trNorm_nonneg _)
    (opNorm_sum_conj_le (sum_place_conjTranspose_mul hK) hU)

/-- Channels are contractions for the trace norm. -/
theorem trNorm_chan_sub_le (hK : ∑ a, (K a)ᴴ * K a = 1) (ρ σ : Matrix (Joint R) (Joint R) ℂ) :
    trNorm (chan D K ρ - chan D K σ) ≤ trNorm (ρ - σ) := by
  rw [← map_sub]
  exact trNorm_chan_le hK _

/-! ### Unitaries on a set of registers -/

theorem place_mem_unitary {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) :
    place D U ∈ unitary (Matrix (Joint R) (Joint R) ℂ) := amp_mem_unitary _ hU

omit [Fintype ι] in
theorem placeSub_mem_unitary (h : D ⊆ A) {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) :
    placeSub h U ∈ unitary (Matrix (Part R A) (Part R A) ℂ) := amp_mem_unitary _ hU

theorem isDensity_unitary (hρ : IsDensity ρ) {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) :
    IsDensity (place D U * ρ * (place D U)ᴴ) where
  psd := hρ.psd.mul_mul_conjTranspose_same _
  tr := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem (place_mem_unitary hU), Matrix.one_mul, hρ.tr]

/-- A unitary does not change the reductions to disjoint regions. -/
theorem marg_unitary_of_disjoint {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) (h : Disjoint A D)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : marg A (place D U * ρ * (place D U)ᴴ) = marg A ρ := by
  have h1 := marg_chan_of_disjoint (K := fun _ : Unit => U)
    (by simpa using Unitary.star_mul_self_of_mem hU) h ρ
  simpa [chan_apply] using h1

/-- A unitary on some of the registers of `A`, or on registers off `A`, does not change `S(A)`. -/
theorem H_unitary {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) (h : D ⊆ A ∨ Disjoint A D)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : H (place D U * ρ * (place D U)ᴴ) A = H ρ A := by
  rcases h with h | h
  · rw [H, marg_place_conj h, ent_unitary (placeSub_mem_unitary h hU), H]
  · rw [H, marg_unitary_of_disjoint hU h, H]

/-- A unitary inside one of the three regions, or off all of them, does not change the conditional
mutual information. -/
theorem cmi_unitary {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) (hA : D ⊆ A ∨ Disjoint A D)
    (hB : D ⊆ B ∨ Disjoint B D) (hC : D ⊆ C ∨ Disjoint C D) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    cmi (place D U * ρ * (place D U)ᴴ) A C B = cmi ρ A C B := by
  have hu : ∀ {S T : Finset ι}, (D ⊆ S ∨ Disjoint S D) → (D ⊆ T ∨ Disjoint T D) →
      (D ⊆ S ∪ T ∨ Disjoint (S ∪ T) D) := by
    intro S T hS hT
    rcases hS with hS | hS
    · exact .inl (hS.trans subset_union_left)
    rcases hT with hT | hT
    · exact .inl (hT.trans subset_union_right)
    exact .inr (disjoint_union_left.mpr ⟨hS, hT⟩)
  rw [cmi, cmi, H_unitary hU (hu hA hB), H_unitary hU (hu hB hC), H_unitary hU hB,
    H_unitary hU (hu (hu hA hB) hC)]

/-- A unitary inside one of the two regions, or off both, does not change the mutual information. -/
theorem mi_unitary {U : Matrix (Part R D) (Part R D) ℂ}
    (hU : U ∈ unitary (Matrix (Part R D) (Part R D) ℂ)) (hA : D ⊆ A ∨ Disjoint A D)
    (hC : D ⊆ C ∨ Disjoint C D) (hρ : IsDensity ρ) :
    mi (place D U * ρ * (place D U)ᴴ) A C = mi ρ A C := by
  rw [mi_eq_cmi hρ, mi_eq_cmi (isDensity_unitary hρ hU)]
  exact cmi_unitary hU hA (.inr (disjoint_empty_left D)) hC ρ

/-! ### Classical registers and channels -/

/-- A classical register stays classical under operations elsewhere. -/
theorem Classical.place_mul_mul (h : Classical i ρ) (hi : i ∉ D)
    (X Y : Matrix (Part R D) (Part R D) ℂ) : Classical i (place D X * ρ * place D Y) := by
  intro x y hxy
  rw [mul_apply]
  refine sum_eq_zero fun v _ => ?_
  rw [mul_apply, sum_mul]
  refine sum_eq_zero fun u _ => ?_
  rw [place_apply, place_apply]
  by_cases h1 : ∀ j, j ∉ D → x j = u j
  · by_cases h2 : ∀ j, j ∉ D → v j = y j
    · rw [h u v (by rwa [← h1 i hi, h2 i hi]), mul_zero, zero_mul]
    · rw [if_neg h2, mul_zero]
  · rw [if_neg h1, zero_mul, zero_mul]

/-- A classical register stays classical under channels elsewhere. -/
theorem Classical.chan (h : Classical i ρ) (hi : i ∉ D) (K : κ → Matrix (Part R D) (Part R D) ℂ) :
    Classical i (chan D K ρ) := by
  intro x y hxy
  rw [chan_apply, Matrix.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  rw [← place_conjTranspose]
  exact h.place_mul_mul hi _ _ x y hxy

/-- Kraus matrices that write a definite letter into the register `i` make it classical. -/
theorem classical_chan (hi : i ∈ D) (r : κ → R i)
    (hr : ∀ a x y, x ⟨i, hi⟩ ≠ r a → K a x y = 0) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Classical i (Reg.chan D K ρ) := by
  intro x y hxy
  rw [chan_apply, Matrix.sum_apply]
  refine sum_eq_zero fun a _ => ?_
  have h0 : ∀ x u : Joint R, x i ≠ r a → place D (K a) x u = 0 := fun x u hx => by
    rw [place_apply, hr a _ _ hx, ite_self]
  rw [mul_apply]
  refine sum_eq_zero fun v _ => ?_
  by_cases hx : x i = r a
  · rw [conjTranspose_apply, h0 y v (fun hy => hxy (hx.trans hy.symm)), star_zero, mul_zero]
  · rw [mul_apply, sum_mul]
    exact sum_eq_zero fun u _ => by rw [h0 x u hx, zero_mul, zero_mul]

/-- Reading registers commutes with a channel on other registers. -/
theorem blockOn_chan {L : Finset ι} (h : Disjoint L D) (r : Part R L)
    (K : κ → Matrix (Part R D) (Part R D) ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    blockOn L r (chan D K ρ) = chan D K (blockOn L r ρ) := by
  rw [chan_apply, chan_apply, map_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [blockOn_eq_place]
  have h1 := (place_commute h (single r r (1 : ℂ)) (K a)).eq
  have h2 := (place_commute h (single r r (1 : ℂ)) (K a)ᴴ).eq
  rw [place_conjTranspose] at h2
  calc _ = place L (single r r 1) * place D (K a) * ρ *
        ((place D (K a))ᴴ * place L (single r r 1)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, ← h2]; simp only [Matrix.mul_assoc]

theorem probOn_chan {L : Finset ι} (hK : ∑ a, (K a)ᴴ * K a = 1) (h : Disjoint L D) (r : Part R L)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : probOn L r (chan D K ρ) = probOn L r ρ := by
  rw [probOn, marg_chan_of_disjoint hK h, probOn]

/-- The conditional states of an output are the outputs of the conditional states. -/
theorem condOn_chan {L : Finset ι} (hK : ∑ a, (K a)ᴴ * K a = 1) (h : Disjoint L D) (r : Part R L)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : condOn L r (chan D K ρ) = chan D K (condOn L r ρ) := by
  rw [condOn, probOn_chan hK h, blockOn_chan h, condOn, map_smul]

theorem probAt_chan (hK : ∑ a, (K a)ᴴ * K a = 1) (hi : i ∉ D) (r : R i)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : probAt i r (chan D K ρ) = probAt i r ρ :=
  probOn_chan hK (disjoint_singleton_left.mpr hi) _ ρ

theorem condAt_chan (hK : ∑ a, (K a)ᴴ * K a = 1) (hi : i ∉ D) (r : R i)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : condAt i r (chan D K ρ) = chan D K (condAt i r ρ) :=
  condOn_chan hK (disjoint_singleton_left.mpr hi) _ ρ

end Channels

section Measurements
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C D S : Finset ι} {i : ι} {ρ : Matrix (Joint R) (Joint R) ℂ}

/-! ### Resetting a register -/

/-- The operator `|b⟩⟨s|` on the register `i`. -/
def ketBra (i : ι) (b s : R i) : Matrix (Part R {i}) (Part R {i}) ℂ := single (letter i b) (letter i s) 1

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (R i)] in
theorem ketBra_conjTranspose (b s : R i) : (ketBra i b s)ᴴ = ketBra i s b := by
  rw [ketBra, conjTranspose_single, star_one, ketBra]

omit [Fintype ι] in
theorem ketBra_mul (b s t c : R i) :
    ketBra i b s * ketBra i t c = if s = t then ketBra i b c else 0 := by
  rw [ketBra, ketBra]
  split_ifs with h
  · rw [h, single_mul_single_same, one_mul, ketBra]
  · rw [single_mul_single_of_ne _ _ _ _ fun h' => h ((letter i).injective h')]

omit [Fintype ι] in
theorem sum_ketBra (i : ι) : ∑ s : R i, ketBra i s s = 1 := by
  have h := (letter (R := R) i).sum_comp fun u => single u u (1 : ℂ)
  refine h.trans ?_
  ext x y
  rw [Matrix.sum_apply, one_apply]
  by_cases hxy : x = y
  · subst hxy; simp [single_apply]
  · rw [if_neg hxy]
    exact sum_eq_zero fun u _ => by
      rw [single_apply, if_neg fun h => hxy (h.1.symm.trans h.2)]

omit [Fintype ι] in
theorem sum_ketBra_conjTranspose_mul (b : R i) :
    ∑ s, (ketBra i b s)ᴴ * ketBra i b s = 1 := by
  simp only [ketBra_conjTranspose, ketBra_mul, if_true, sum_ketBra]

/-- The channel that discards the content of the register `i` and prepares the letter `b` there. -/
def reset (i : ι) (b : R i) : Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Joint R) (Joint R) ℂ :=
  chan {i} (ketBra i b)

theorem reset_apply (b : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    reset i b ρ = ∑ s, place {i} (ketBra i b s) * ρ * place {i} (ketBra i s b) := by
  rw [reset, chan_apply]
  simp only [← place_conjTranspose, ketBra_conjTranspose]

/-- After a reset the register has a definite reading. -/
theorem blockOn_reset (b : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    blockOn {i} (letter i b) (reset i b ρ) = reset i b ρ := by
  rw [blockOn_eq_place, reset_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  change place {i} (ketBra i b b) * _ * place {i} (ketBra i b b) = _
  rw [show ∀ P Q S : Matrix (Joint R) (Joint R) ℂ, P * (Q * ρ * S) * P = P * Q * ρ * (S * P) by
    intro P Q S; simp only [Matrix.mul_assoc], ← map_mul, ← map_mul, ketBra_mul, ketBra_mul, if_pos rfl,
    if_pos rfl]

theorem blockOn_reset_of_ne {b c : R i} (h : c ≠ b) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    blockOn {i} (letter i c) (reset i b ρ) = 0 := by
  rw [← blockOn_reset]
  ext x y
  rw [blockOn_apply, blockOn_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · exact absurd ((letter i).injective (h1.1.symm.trans h2.1)) h
  · rfl
  · rfl

theorem classical_reset (b : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) : Classical i (reset i b ρ) := by
  intro x y hxy
  rw [← blockOn_reset, blockOn_apply, if_neg]
  rw [restrict_singleton_eq_letter, restrict_singleton_eq_letter]
  exact fun h => hxy (h.1.trans h.2.symm)

theorem reset_reset (b c : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    reset i c (reset i b ρ) = reset i c ρ := by
  have e : ∀ P Q S T : Matrix (Joint R) (Joint R) ℂ, P * (Q * ρ * S) * T = P * Q * ρ * (S * T) := by
    intro P Q S T; simp only [Matrix.mul_assoc]
  simp only [reset_apply, mul_sum, sum_mul, e, ← map_mul, ketBra_mul]
  rw [sum_eq_single b]
  · simp only [if_true]
  · intro t _ ht
    refine sum_eq_zero fun s _ => ?_
    rw [if_neg ht, map_zero, Matrix.zero_mul, Matrix.zero_mul]
  · simp

/-- A reset commutes with operations on the other registers. -/
theorem reset_place_mul_mul (hi : i ∉ D) (b : R i) (X Y : Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    reset i b (place D X * ρ * place D Y) = place D X * reset i b ρ * place D Y := by
  have hd : Disjoint {i} D := disjoint_singleton_left.mpr hi
  simp only [reset_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  have h1 := (place_commute hd (ketBra i b s) X).eq
  have h2 := (place_commute hd (ketBra i s b) Y).eq
  calc _ = place {i} (ketBra i b s) * place D X * ρ * (place D Y * place {i} (ketBra i s b)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, ← h2]; simp only [Matrix.mul_assoc]

theorem isDensity_reset (hρ : IsDensity ρ) (b : R i) : IsDensity (reset i b ρ) :=
  isDensity_chan hρ (sum_ketBra_conjTranspose_mul b)

theorem marg_reset (hi : i ∉ A) (b : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (reset i b ρ) = marg A ρ :=
  marg_chan_of_disjoint (sum_ketBra_conjTranspose_mul b) (disjoint_singleton_right.mpr hi) ρ

theorem H_reset (hi : i ∉ A) (b : R i) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    H (reset i b ρ) A = H ρ A := by rw [H, H, marg_reset hi]

/-- A register that has been reset may be added to any region. -/
theorem H_reset_insert (hρ : IsDensity ρ) (hi : i ∉ A) (b : R i) :
    H (reset i b ρ) (insert i A) = H ρ A := by
  rw [insert_eq, H_union_of_H_eq_zero (isDensity_reset hρ b), H_reset hi]
  refine H_eq_zero_of_fixed (isDensity_reset hρ b) (restrict₂ sdiff_subset (letter i b)) fun x y hxy => ?_
  rw [← blockOn_reset, blockOn_apply] at hxy
  have h1 := (ite_ne_right_iff.mp hxy).1
  rw [← h1.1]
  exact ⟨rfl, by rw [h1.1, ← h1.2]; rfl⟩

/-! ### Measurements and their outcomes -/

section Outcomes
variable {κ : Type*} [Fintype κ] {M : κ → Matrix (Part R D) (Part R D) ℂ}

/-- The probability of the outcome `a` of a measurement with Kraus matrices `M`. -/
def outcomeProb (D : Finset ι) (M : κ → Matrix (Part R D) (Part R D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : ℝ := (place D (M a) * ρ * (place D (M a))ᴴ).trace.re

/-- The state after the outcome `a`. It is zero if this outcome has probability zero. -/
def outcomeState (D : Finset ι) (M : κ → Matrix (Part R D) (Part R D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : Matrix (Joint R) (Joint R) ℂ :=
  (((outcomeProb D M a ρ)⁻¹ : ℝ) : ℂ) • (place D (M a) * ρ * (place D (M a))ᴴ)

omit [Fintype κ] in
theorem outcomeProb_nonneg (hρ : IsDensity ρ) (M : κ → Matrix (Part R D) (Part R D) ℂ) (a : κ) :
    0 ≤ outcomeProb D M a ρ :=
  (Complex.nonneg_iff.mp (hρ.psd.mul_mul_conjTranspose_same (place D (M a))).trace_nonneg).1

/-- The probabilities of the outcomes sum to one. -/
theorem sum_outcomeProb (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) :
    ∑ a, outcomeProb D M a ρ = 1 := by
  have h := trace_chan hM ρ
  rw [chan_apply, trace_sum, hρ.tr] at h
  have h1 := congrArg Complex.re h
  rwa [Complex.re_sum, Complex.one_re] at h1

omit [Fintype κ] in
/-- The state after an outcome of positive probability is a density. -/
theorem isDensity_outcomeState (hρ : IsDensity ρ) {a : κ} (h : outcomeProb D M a ρ ≠ 0) :
    IsDensity (outcomeState D M a ρ) where
  psd := posSemidef_smul_nonneg (hρ.psd.mul_mul_conjTranspose_same _)
    (inv_nonneg.mpr (outcomeProb_nonneg hρ M a))
  tr := by
    have h1 := (Complex.nonneg_iff.mp
      (hρ.psd.mul_mul_conjTranspose_same (place D (M a))).trace_nonneg).2
    have h2 : (place D (M a) * ρ * (place D (M a))ᴴ).trace = (outcomeProb D M a ρ : ℂ) :=
      Complex.ext rfl h1.symm
    rw [outcomeState, trace_smul, h2, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
      Complex.ofReal_one]

omit [Fintype κ] in
/-- Also when the outcome has probability zero. -/
theorem outcomeProb_smul_outcomeState (hρ : IsDensity ρ) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (a : κ) : (outcomeProb D M a ρ : ℂ) • outcomeState D M a ρ =
      place D (M a) * ρ * (place D (M a))ᴴ := by
  have hpsd := hρ.psd.mul_mul_conjTranspose_same (place D (M a))
  by_cases h : outcomeProb D M a ρ = 0
  · have h2 : (place D (M a) * ρ * (place D (M a))ᴴ).trace = 0 :=
      Complex.ext h (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
    rw [h, Complex.ofReal_zero, zero_smul, hpsd.trace_eq_zero_iff.mp h2]
  · rw [outcomeState, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

/-- The unrecorded output is the mixture of the states after the outcomes. -/
theorem sum_outcomeProb_smul_outcomeState (hρ : IsDensity ρ)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) :
    ∑ a, (outcomeProb D M a ρ : ℂ) • outcomeState D M a ρ = chan D M ρ := by
  simp only [outcomeProb_smul_outcomeState hρ, chan_apply]

/-- A measurement inside the conditioner does not decrease a conditional entropy on average. -/
theorem H_sub_le_sum_outcome (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hD : D ⊆ A)
    (hA : A ⊆ S) : H ρ S - H ρ A ≤
      ∑ a, outcomeProb D M a ρ * (H (outcomeState D M a ρ) S - H (outcomeState D M a ρ) A) := by
  classical
  have hL : ∑ a, (placeSub hD (M a))ᴴ * placeSub hD (M a) = 1 := by
    simp only [← placeSub_conjTranspose, ← map_mul, ← map_sum, hM, map_one]
  set e := join (R := R) (disjoint_sdiff (s := A) (t := S)) (union_sdiff_of_subset hA)
  have h := ent_instrument_le hL (((hρ.marg S).psd).submatrix e)
    (N := fun a => (marg S (place D (M a) * ρ * (place D (M a))ᴴ)).submatrix e e)
    fun a => marg_place_submatrix hD hA (M a) ρ
  rw [matPtrace2_marg, ent_submatrix] at h
  rw [H, H]
  refine h.trans_eq (sum_congr rfl fun a _ => ?_)
  have h1 := fun B => (ent_marg_smul (outcomeProb_nonneg hρ M)
    (fun a ha => isDensity_outcomeState hρ ha) B a).2
  rw [matPtrace2_marg, ent_submatrix, ← outcomeProb_smul_outcomeState hρ, h1, h1]
  ring

/-- Data processing for a measurement at one end, on average over the outcomes. -/
theorem sum_outcomeProb_mul_cmi_le (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hA : D ⊆ A)
    (hC : Disjoint D C) (hB : Disjoint D B) :
    ∑ a, outcomeProb D M a ρ * cmi (outcomeState D M a ρ) A C B ≤ cmi ρ A C B := by
  classical
  have h1 := H_sub_le_sum_outcome hρ hM (hA.trans (subset_union_left : A ⊆ A ∪ B))
    (subset_union_left : A ∪ B ⊆ A ∪ B ∪ C)
  have h2 := H_sub_concave (outcomeProb_nonneg hρ M) (fun a ha => isDensity_outcomeState hρ ha) C B
  rw [sum_outcomeProb_smul_outcomeState hρ, union_comm C B, H_chan_of_disjoint hM hB.symm,
    H_chan_of_disjoint hM (disjoint_union_right.mpr ⟨hB, hC⟩).symm] at h2
  have h3 : ∑ a, outcomeProb D M a ρ * cmi (outcomeState D M a ρ) A C B =
      ∑ a, outcomeProb D M a ρ * (H (outcomeState D M a ρ) (B ∪ C) - H (outcomeState D M a ρ) B) -
      ∑ a, outcomeProb D M a ρ *
        (H (outcomeState D M a ρ) (A ∪ B ∪ C) - H (outcomeState D M a ρ) (A ∪ B)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [cmi]; ring
  rw [h3, cmi]
  linarith

/-- The mean mutual information after a measurement at one end does not increase. -/
theorem sum_outcomeProb_mul_mi_le (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hA : D ⊆ A)
    (hC : Disjoint D C) : ∑ a, outcomeProb D M a ρ * mi (outcomeState D M a ρ) A C ≤ mi ρ A C := by
  rw [mi_eq_cmi hρ]
  refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_))
    (sum_outcomeProb_mul_cmi_le hρ hM hA hC (disjoint_empty_right D))
  by_cases h : outcomeProb D M a ρ = 0
  · rw [h, zero_mul, zero_mul]
  · rw [mi_eq_cmi (isDensity_outcomeState hρ h)]

end Outcomes

/-! ### Measurements with a classical record -/

section Record
variable {κ : Type*} [Fintype κ] {M : κ → Matrix (Part R D) (Part R D) ℂ} {r : κ → R i}

/-- Measure the registers in `D` with Kraus matrices `M a`, and write the letter `r a` into the
register `i`, whose previous content is discarded. -/
def record (i : ι) (r : κ → R i) (D : Finset ι) (M : κ → Matrix (Part R D) (Part R D) ℂ) :
    Matrix (Joint R) (Joint R) ℂ →ₗ[ℂ] Matrix (Joint R) (Joint R) ℂ :=
  ∑ a, reset i (r a) ∘ₗ chan D fun _ : Unit => M a

theorem record_apply (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    record i r D M ρ = ∑ a, reset i (r a) (place D (M a) * ρ * (place D (M a))ᴴ) := by
  simp [record, LinearMap.sum_apply, chan_apply]

/-- Kraus matrices of `record`. -/
def recordKraus (i : ι) (r : κ → R i) (D : Finset ι) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (p : κ × R i) : Matrix (Part R (insert i D)) (Part R (insert i D)) ℂ :=
  placeSub (singleton_subset_iff.mpr (mem_insert_self i D)) (ketBra i (r p.1) p.2) *
    placeSub (subset_insert i D) (M p.1)

omit [Fintype κ] in
theorem place_recordKraus (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ) (p : κ × R i) :
    place (insert i D) (recordKraus i r D M p) =
      place {i} (ketBra i (r p.1) p.2) * place D (M p.1) := by
  rw [recordKraus, map_mul, place_placeSub, place_placeSub]

/-- A measurement with a record is a channel on the measured registers and the record. -/
theorem record_eq_chan (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    record i r D M ρ = chan (insert i D) (recordKraus i r D M) ρ := by
  rw [record_apply, chan_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [reset_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [place_recordKraus, conjTranspose_mul, ← place_conjTranspose {i}, ketBra_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem sum_recordKraus [Nonempty (Joint R)] (r : κ → R i) (hM : ∑ a, (M a)ᴴ * M a = 1) :
    ∑ p, (recordKraus i r D M p)ᴴ * recordKraus i r D M p = 1 := by
  apply place_injective (insert i D)
  have e : ∀ p : κ × R i, place (insert i D) ((recordKraus i r D M p)ᴴ * recordKraus i r D M p) =
      (place D (M p.1))ᴴ * place {i} (ketBra i p.2 p.2) * place D (M p.1) := fun p => by
    rw [map_mul, place_conjTranspose, place_recordKraus, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (place {i} _), ← place_conjTranspose {i}, ← map_mul, ketBra_conjTranspose,
      ketBra_mul, if_pos rfl, Matrix.mul_assoc]
  rw [map_sum, map_one, Fintype.sum_prod_type]
  simp only [e, ← sum_mul, ← mul_sum, ← map_sum, sum_ketBra, map_one, Matrix.mul_one]
  exact sum_place_conjTranspose_mul hM

/-- A measurement with a record gives a density. -/
theorem isDensity_record (hρ : IsDensity ρ) (r : κ → R i) (hM : ∑ a, (M a)ᴴ * M a = 1) :
    IsDensity (record i r D M ρ) := by
  haveI := hρ.nonempty
  rw [record_eq_chan]
  exact isDensity_chan hρ (sum_recordKraus r hM)

/-- The record is classical. -/
theorem classical_record (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : Classical i (record i r D M ρ) := by
  rw [record_apply]
  exact Classical.sum fun a _ => classical_reset _ _

/-- Other classical registers stay classical. -/
theorem Classical.record {j : ι} (h : Classical j ρ) (hj : j ∉ insert i D) (r : κ → R i)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) : Classical j (record i r D M ρ) := by
  rw [record_eq_chan]
  exact h.chan hj _

/-- Without the record one has the unrecorded channel. -/
theorem marg_record (hi : i ∉ A) (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : marg A (record i r D M ρ) = marg A (chan D M ρ) := by
  rw [record_apply, chan_apply, map_sum, map_sum]
  exact sum_congr rfl fun a _ => marg_reset hi _ _

theorem H_record (hi : i ∉ A) (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : H (record i r D M ρ) A = H (chan D M ρ) A := by
  rw [H, H, marg_record hi]

/-- Regions without the measured registers and the record do not change. -/
theorem marg_record_of_disjoint (hi : i ∉ A) (hA : Disjoint A D) (r : κ → R i)
    (hM : ∑ a, (M a)ᴴ * M a = 1) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    marg A (record i r D M ρ) = marg A ρ := by
  rw [marg_record hi, marg_chan_of_disjoint hM hA]

/-- The previous content of the record register is irrelevant. -/
theorem record_reset (hi : i ∉ D) (r : κ → R i) (M : κ → Matrix (Part R D) (Part R D) ℂ) (b : R i)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : record i r D M (reset i b ρ) = record i r D M ρ := by
  rw [record_apply, record_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [← place_conjTranspose, ← reset_place_mul_mul hi, reset_reset]

/-- Data processing for a measurement at one end, whose record joins this end. -/
theorem cmi_record_le (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (r : κ → R i) (hA : D ⊆ A)
    (hC : Disjoint D C) (hB : Disjoint D B) (hi : i ∉ A ∪ B ∪ C) :
    cmi (record i r D M ρ) (insert i A) C B ≤ cmi ρ A C B := by
  haveI := hρ.nonempty
  simp only [mem_union, not_or] at hi
  obtain ⟨w⟩ := hρ.nonempty
  have hρ' := isDensity_reset hρ (w i)
  rw [← record_reset (fun h => hi.1.1 (hA h)) r M (w i), record_eq_chan]
  have h := cmi_chan_le hρ' (sum_recordKraus r hM) (insert_subset_insert i hA)
    (disjoint_insert_left.mpr ⟨hi.2, hC⟩) (disjoint_insert_left.mpr ⟨hi.1.2, hB⟩)
  refine h.trans_eq ?_
  rw [cmi, cmi, insert_union, insert_union, H_reset_insert hρ, H_reset_insert hρ, H_reset, H_reset]
  all_goals simp [hi.1.1, hi.1.2, hi.2]

/-- The information gained by the record plus the information left when the record is known is at
most the original information. -/
theorem cmi_record_add_le (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (r : κ → R i) (hA : D ⊆ A)
    (hC : Disjoint D C) (hB : Disjoint D B) (hi : i ∉ A ∪ B ∪ C) :
    cmi (record i r D M ρ) {i} C B + cmi (record i r D M ρ) A C (insert i B) ≤ cmi ρ A C B := by
  refine le_trans (le_of_eq ?_) (cmi_record_le hρ hM r hA hC hB hi)
  rw [insert_eq i A, cmi_chain_left, union_comm B, ← insert_eq]

theorem blockOn_record (hr : r.Injective) (M : κ → Matrix (Part R D) (Part R D) ℂ) (a : κ)
    (ρ : Matrix (Joint R) (Joint R) ℂ) :
    blockOn {i} (letter i (r a)) (record i r D M ρ) =
      reset i (r a) (place D (M a) * ρ * (place D (M a))ᴴ) := by
  rw [record_apply, map_sum, sum_eq_single a (fun b _ hb => blockOn_reset_of_ne (fun h => hb (hr h.symm)) _)
    (fun h => absurd (mem_univ a) h), blockOn_reset]

/-- The record reads `r a` with the probability of the outcome `a`. -/
theorem probAt_record (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hr : r.Injective) (a : κ) :
    probAt i (r a) (record i r D M ρ) = outcomeProb D M a ρ := by
  have h := trace_blockOn' (isDensity_record hρ r hM) (letter i (r a))
  rw [blockOn_record hr, reset, trace_chan (sum_ketBra_conjTranspose_mul _)] at h
  rw [outcomeProb, h]
  rfl

theorem probAt_record_of_notMem {b : R i} (hb : b ∉ Set.range r)
    (M : κ → Matrix (Part R D) (Part R D) ℂ) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    probAt i b (record i r D M ρ) = 0 := by
  have h : blockOn {i} (letter i b) (record i r D M ρ) = 0 := by
    rw [record_apply, map_sum]
    exact sum_eq_zero fun a _ => blockOn_reset_of_ne (fun h => hb ⟨a, h.symm⟩) _
  rw [probAt, probOn, ← trace_blockOn, h, trace_zero, Complex.zero_re]

/-- Conditioning on the record gives the state after the corresponding outcome. -/
theorem marg_condAt_record (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hr : r.Injective)
    (hi : i ∉ A) (a : κ) :
    marg A (condAt i (r a) (record i r D M ρ)) = marg A (outcomeState D M a ρ) := by
  have h := probAt_record hρ hM hr a
  rw [condAt, condOn, blockOn_record hr, map_smul, marg_reset hi, outcomeState, map_smul, ← h]
  rfl

theorem H_condAt_record (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hr : r.Injective)
    (hi : i ∉ A) (a : κ) :
    H (condAt i (r a) (record i r D M ρ)) A = H (outcomeState D M a ρ) A := by
  rw [H, H, marg_condAt_record hρ hM hr hi]

/-- The conditional mutual information given the record is the average over the outcomes. -/
theorem cmi_record_eq_sum (hρ : IsDensity ρ) (hM : ∑ a, (M a)ᴴ * M a = 1) (hr : r.Injective)
    (hi : i ∉ A ∪ B ∪ C) :
    cmi (record i r D M ρ) A C (insert i B) =
      ∑ a, outcomeProb D M a ρ * cmi (outcomeState D M a ρ) A C B := by
  have hi' : (i ∉ A ∧ i ∉ B) ∧ i ∉ C := by simpa only [mem_union, not_or] using hi
  rw [cmi_insert_classical (isDensity_record hρ r hM) (classical_record r M ρ)]
  have h1 : ∀ a, probAt i (r a) (record i r D M ρ) * cmi (condAt i (r a) (record i r D M ρ)) A C B =
      outcomeProb D M a ρ * cmi (outcomeState D M a ρ) A C B := fun a => by
    rw [probAt_record hρ hM hr, cmi, cmi]
    simp only [H_condAt_record hρ hM hr (A := A ∪ B) (by simp [hi'.1.1, hi'.1.2]),
      H_condAt_record hρ hM hr (A := B ∪ C) (by simp [hi'.1.2, hi'.2]),
      H_condAt_record hρ hM hr hi'.1.2, H_condAt_record hρ hM hr hi]
  rw [← sum_congr rfl fun a _ => h1 a]
  refine (Fintype.sum_of_injective r hr _ _ (fun b hb => ?_) fun _ => rfl).symm
  rw [probAt_record_of_notMem hb, zero_mul]

end Record

end Measurements

/-! ### Fresh registers -/

section Extend
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A : Finset ι} {i : ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
  {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {φ : ι' ↪ ι} {w₀ : Joint R}
  {τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ}

/-- The state `τ` on the registers `φ j`, with every other register in the basis state given by the
letters of `w₀`. This adds fresh registers to a state. -/
def extend (φ : ι' ↪ ι) (w₀ : Joint R)
    (τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ) :
    Matrix (Joint R) (Joint R) ℂ :=
  of fun x y => if ∀ i, i ∉ univ.map φ → x i = w₀ i ∧ y i = w₀ i then
    τ (fun j => x (φ j)) (fun j => y (φ j)) else 0

omit [∀ i, Fintype (R i)] [DecidableEq ι'] in
theorem extend_apply (φ : ι' ↪ ι) (w₀ : Joint R)
    (τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ) (x y : Joint R) :
    extend φ w₀ τ x y = if ∀ i, i ∉ univ.map φ → x i = w₀ i ∧ y i = w₀ i then
      τ (fun j => x (φ j)) (fun j => y (φ j)) else 0 := rfl

omit [DecidableEq ι'] in
/-- The fresh registers do not change the state of the others. -/
@[simp] theorem pull_extend (φ : ι' ↪ ι) (w₀ : Joint R)
    (τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ) :
    pull φ (extend φ w₀ τ) = τ := by
  ext x y
  have key : ∀ (x : Joint fun j => R (φ j)) (z : Part R (univ.map φ)ᶜ) (j : ι'),
      glue (univ.map φ) (mapPart φ rfl (univEquiv.symm x), z) (φ j) = x j := fun x z j =>
    (glue_apply_mem _ _ (mem_map_of_mem φ (mem_univ j))).trans
      (mapPart_apply φ rfl (univEquiv.symm x) (mem_univ j) _)
  rw [pull_apply, sum_eq_single ((univ.map φ)ᶜ.restrict w₀)]
  · rw [extend_apply, if_pos]
    · simp only [key]
    · intro i hi
      rw [glue_apply_notMem _ _ hi, glue_apply_notMem _ _ hi]
      exact ⟨rfl, rfl⟩
  · intro z _ hz
    rw [extend_apply, if_neg]
    refine fun h => hz (funext fun i => ?_)
    have hi := mem_compl.mp i.2
    have h1 := (h i hi).1
    rwa [glue_apply_notMem _ _ hi] at h1
  · simp

/-- Fresh registers in basis states give a density. -/
theorem isDensity_extend (hτ : IsDensity τ) (w₀ : Joint R) : IsDensity (extend φ w₀ τ) where
  psd := by
    have e : extend φ w₀ τ = diagonal (fun x : Joint R =>
        if ∀ i, i ∉ univ.map φ → x i = w₀ i then (1 : ℂ) else 0) *
        τ.submatrix (fun x j => x (φ j)) (fun x j => x (φ j)) *
        (diagonal fun x : Joint R => if ∀ i, i ∉ univ.map φ → x i = w₀ i then (1 : ℂ) else 0)ᴴ := by
      ext x y
      rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, extend_apply, Pi.star_apply,
        submatrix_apply]
      by_cases h1 : ∀ i, i ∉ univ.map φ → x i = w₀ i
      · by_cases h2 : ∀ i, i ∉ univ.map φ → y i = w₀ i
        · rw [if_pos fun i hi => ⟨h1 i hi, h2 i hi⟩, if_pos h1, if_pos h2]; simp
        · rw [if_neg fun h => h2 fun i hi => (h i hi).2, if_neg h2]; simp
      · rw [if_neg fun h => h1 fun i hi => (h i hi).1, if_neg h1]; simp
    rw [e]
    exact (hτ.psd.submatrix _).mul_mul_conjTranspose_same _
  tr := by rw [← trace_pull φ, pull_extend, hτ.tr]

/-- Entropies of a state with fresh registers. -/
theorem H_extend_map (φ : ι' ↪ ι) (w₀ : Joint R)
    (τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ) (A : Finset ι') :
    H (extend φ w₀ τ) (A.map φ) = H τ A := by
  rw [← H_pull, pull_extend]

theorem H_extend_of_disjoint (hτ : IsDensity τ) (h : Disjoint A (univ.map φ)) :
    H (extend φ w₀ τ) A = 0 := by
  refine H_eq_zero_of_fixed (isDensity_extend hτ w₀) (A.restrict w₀) fun x y hxy => ?_
  rw [extend_apply] at hxy
  have h1 := (ite_ne_right_iff.mp hxy).1
  exact ⟨funext fun i => (h1 i (disjoint_left.mp h i.2)).1,
    funext fun i => (h1 i (disjoint_left.mp h i.2)).2⟩

/-- Fresh registers may be added to any region. -/
theorem H_extend_union (hτ : IsDensity τ) (h : Disjoint A (univ.map φ)) (B : Finset ι) :
    H (extend φ w₀ τ) (A ∪ B) = H (extend φ w₀ τ) B :=
  H_union_of_H_eq_zero (isDensity_extend hτ w₀)
    (H_extend_of_disjoint hτ (h.mono_left sdiff_subset))

omit [∀ i, Fintype (R i)] [DecidableEq ι'] in
theorem Classical.extend {j : ι'} (h : Classical j τ) (w₀ : Joint R) :
    Classical (φ j) (extend φ w₀ τ) := by
  intro x y hxy
  rw [extend_apply, h _ _ hxy, ite_self]

omit [∀ i, Fintype (R i)] [DecidableEq ι'] in
theorem classical_extend (hi : i ∉ univ.map φ) (w₀ : Joint R)
    (τ : Matrix (Joint fun j => R (φ j)) (Joint fun j => R (φ j)) ℂ) :
    Classical i (extend φ w₀ τ) := by
  intro x y hxy
  rw [extend_apply, if_neg]
  exact fun h => hxy ((h i hi).1.trans (h i hi).2.symm)

end Extend

/-! ### Product states and trace defects -/

section Products
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem IsDensity.kronecker {ρ : Matrix X X ℂ} {σ : Matrix Y Y ℂ} (hρ : IsDensity ρ)
    (hσ : IsDensity σ) : IsDensity (ρ ⊗ₖ σ) := by
  classical
  exact ⟨hρ.psd.kronecker hσ.psd, by rw [trace_kronecker, hρ.tr, hσ.tr, one_mul]⟩

/-- Entropies of independent systems add. -/
theorem ent_kronecker {ρ : Matrix X X ℂ} {σ : Matrix Y Y ℂ} (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    ent (ρ ⊗ₖ σ) = ent ρ + ent σ := by
  obtain ⟨U, hU, hd⟩ := exists_diag hρ.psd.1
  obtain ⟨V, hV, he⟩ := exists_diag hσ.psd.1
  set d := hρ.psd.1.eigenvalues
  set e := hσ.psd.1.eigenvalues
  have hUV : U ⊗ₖ V ∈ unitaryGroup (X × Y) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
      ← star_eq_conjTranspose, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hU,
      mem_unitaryGroup_iff.mp hV, one_kronecker_one]
  have h : ρ ⊗ₖ σ = U ⊗ₖ V * diagonal (fun p : X × Y => ((d p.1 * e p.2 : ℝ) : ℂ)) * (U ⊗ₖ V)ᴴ := by
    have h1 : (diagonal fun p : X × Y => ((d p.1 * e p.2 : ℝ) : ℂ)) =
        diagonal (fun i => (d i : ℂ)) ⊗ₖ diagonal (fun j => (e j : ℂ)) := by
      rw [diagonal_kronecker_diagonal]
      simp only [Complex.ofReal_mul]
    rw [h1, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, ← hd, ← he]
  have h1 : ∑ i, d i = 1 := by rw [← trace_eq_sum, hρ.tr, Complex.one_re]
  have h2 : ∑ j, e j = 1 := by rw [← trace_eq_sum, hσ.tr, Complex.one_re]
  rw [ent_eq_of_diag hUV (d := fun p => d p.1 * e p.2)
    (fun p => mul_nonneg (hρ.psd.eigenvalues_nonneg _) (hσ.psd.eigenvalues_nonneg _)) h,
    Fintype.sum_prod_type, ent_eq_sum hρ.psd, ent_eq_sum hσ.psd]
  simp only [Real.negMulLog_mul, sum_add_distrib, ← mul_sum, ← sum_mul, h1, h2, one_mul]
  rfl

omit [Fintype Y] [DecidableEq Y] in
theorem trace_mul_log {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    (ρ * hermFn hρ.1 Real.log).trace.re = -ent ρ := by
  have h3 := hermFn_mul hρ.1 id Real.log
  rw [hermFn_eq_spectral hρ.1] at h3
  rw [h3, hermFn_trace, Complex.re_sum, ent_eq_sum hρ, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [Complex.ofReal_re, Real.negMulLog]; simp

omit [Fintype Y] [DecidableEq Y] in
/-- Pinsker's inequality against a positive definite density, in dual form. -/
theorem pinsker_test {ρ σ : Matrix X X ℂ} (hρ : IsDensity ρ) (hσ : σ.PosDef) (htr : σ.trace = 1)
    {U : Matrix X X ℂ} (hU : ‖U‖ ≤ 1) :
    ‖((ρ - σ) * U).trace‖ ^ 2 ≤ 2 * (-ent ρ - (ρ * hermFn hσ.1 Real.log).trace.re) := by
  let r := Gibbs.State.ofMatrix ρ hρ.psd hρ.tr
  let s := Gibbs.State.ofMatrix σ hσ.posSemidef htr
  have h := r.pinsker_sharp s (fun i => hσ.eigenvalues_pos i) U
  have h1 : r.mean U - s.mean U = ((ρ - σ) * U).trace := by
    rw [Gibbs.State.mean, Gibbs.State.mean, Gibbs.State.ofMatrix_mat, Gibbs.State.ofMatrix_mat,
      Matrix.sub_mul, trace_sub]
  have h3 : r.entropy s = -ent ρ - (ρ * hermFn hσ.1 Real.log).trace.re := by
    rw [Gibbs.State.entropy, Gibbs.State.mean, Gibbs.State.ofMatrix_mat]
    change (ρ * (hermFn hρ.psd.1 Real.log - hermFn hσ.1 Real.log)).trace.re = _
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re, trace_mul_log hρ.psd]
  have h4 := r.entropy_nonneg s fun i => hσ.eigenvalues_pos i
  rw [h1] at h
  rw [← h3]
  exact h.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hU))

/-- Pinsker's inequality for the mutual information of two systems, for faithful marginals. -/
theorem pinsker_prod_posDef {ω : Matrix (X × Y) (X × Y) ℂ} (hω : IsDensity ω)
    (hX : (matPtrace2 ω).PosDef) (hY : (matPtrace1 ω).PosDef) {U : Matrix (X × Y) (X × Y) ℂ}
    (hU : ‖U‖ ≤ 1) : ‖((ω - matPtrace2 ω ⊗ₖ matPtrace1 ω) * U).trace‖ ^ 2 ≤
      2 * (ent (matPtrace2 ω) + ent (matPtrace1 ω) - ent ω) := by
  have hXd : IsDensity (matPtrace2 ω) := ⟨hX.posSemidef, by rw [trace_matPtrace2, hω.tr]⟩
  have hYd : IsDensity (matPtrace1 ω) := ⟨hY.posSemidef, by rw [trace_matPtrace1, hω.tr]⟩
  have hσ : (matPtrace2 ω ⊗ₖ matPtrace1 ω).PosDef := matKron_posDef hX hY
  have h := pinsker_test hω hσ (hXd.kronecker hYd).tr hU
  have h1 : (ω * hermFn hσ.1 Real.log).trace.re = -ent (matPtrace2 ω) - ent (matPtrace1 ω) := by
    have h2 := matKron_hermFn_log hX hY
    change hermFn hσ.1 Real.log = _ at h2
    rw [h2, Matrix.mul_add, trace_add, trace_mul_matKron_left, trace_mul_matKron_right, Complex.add_re,
      trace_mul_log hX.posSemidef, trace_mul_log hY.posSemidef]
    ring
  rw [h1] at h
  linarith

/-- Pinsker's inequality for the mutual information of two systems. -/
theorem pinsker_prod {ω : Matrix (X × Y) (X × Y) ℂ} (hω : IsDensity ω) :
    trNorm (ω - matPtrace2 ω ⊗ₖ matPtrace1 ω) ^ 2 ≤
      2 * (ent (matPtrace2 ω) + ent (matPtrace1 ω) - ent ω) := by
  haveI := hω.nonempty
  haveI : Nonempty X := (nonempty_prod.mp hω.nonempty).1
  haveI : Nonempty Y := (nonempty_prod.mp hω.nonempty).2
  have hdX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hdY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have hωX := posSemidef_matPtrace2 hω.psd
  have hωY := posSemidef_matPtrace1 hω.psd
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 2)⁻¹
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k < 1 := fun k => inv_lt_one_of_one_lt₀ (by
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hε : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
    refine h.congr fun k => ?_
    simp [ε, one_div]
  -- the mixtures with the uniform density
  let W : ℝ → Matrix (X × Y) (X × Y) ℂ := fun t =>
    ((1 - t : ℝ) : ℂ) • ω + ((t / Fintype.card (X × Y) : ℝ) : ℂ) • 1
  let WX : ℝ → Matrix X X ℂ := fun t =>
    ((1 - t : ℝ) : ℂ) • matPtrace2 ω + ((t / Fintype.card X : ℝ) : ℂ) • 1
  let WY : ℝ → Matrix Y Y ℂ := fun t =>
    ((1 - t : ℝ) : ℂ) • matPtrace1 ω + ((t / Fintype.card Y : ℝ) : ℂ) • 1
  have hX : ∀ t, matPtrace2 (W t) = WX t := fun t => by
    simp only [W, WX, matPtrace2_add, matPtrace2_smul, matPtrace2_one, smul_smul, Fintype.card_prod]
    congr 2
    push_cast
    field_simp
  have hY : ∀ t, matPtrace1 (W t) = WY t := fun t => by
    simp only [W, WY, matPtrace1_add, matPtrace1_smul, matPtrace1_one, smul_smul, Fintype.card_prod]
    congr 2
    push_cast
    field_simp
  have hpos : ∀ k, IsDensity (W (ε k)) := fun k => by
    have hd : (0 : ℝ) < Fintype.card (X × Y) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨(posSemidef_smul_nonneg hω.psd (sub_nonneg.mpr (hε1 k).le)).add
      (posSemidef_smul_nonneg .one (div_nonneg (hε0 k).le hd.le)), ?_⟩
    simp only [W, trace_add, trace_smul, hω.tr, trace_one, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd.ne', ← Complex.ofReal_add]
    simp
  have hXpos : ∀ k, (WX (ε k)).PosDef := fun k =>
    PosDef.posSemidef_add (posSemidef_smul_nonneg hωX (sub_nonneg.mpr (hε1 k).le))
      (posDef_smul_real PosDef.one (div_pos (hε0 k) hdX))
  have hYpos : ∀ k, (WY (ε k)).PosDef := fun k =>
    PosDef.posSemidef_add (posSemidef_smul_nonneg hωY (sub_nonneg.mpr (hε1 k).le))
      (posDef_smul_real PosDef.one (div_pos (hε0 k) hdY))
  -- the test inequality in the limit
  have key : ∀ U ∈ unitaryGroup (X × Y) ℂ,
      ‖(U * (ω - matPtrace2 ω ⊗ₖ matPtrace1 ω)).trace‖ ^ 2 ≤
        2 * (ent (matPtrace2 ω) + ent (matPtrace1 ω) - ent ω) := by
    intro U hU
    have h1 : ∀ k, ‖((W (ε k) - WX (ε k) ⊗ₖ WY (ε k)) * U).trace‖ ^ 2 ≤
        2 * (ent (WX (ε k)) + ent (WY (ε k)) - ent (W (ε k))) := fun k => by
      have h := pinsker_prod_posDef (hpos k) (by rw [hX]; exact hXpos k) (by rw [hY]; exact hYpos k)
        (opNorm_unitary_le hU)
      rwa [hX, hY] at h
    have h2 : Filter.Tendsto (fun k => 2 * (ent (WX (ε k)) + ent (WY (ε k)) - ent (W (ε k))))
        Filter.atTop (nhds (2 * (ent (matPtrace2 ω) + ent (matPtrace1 ω) - ent ω))) := by
      have k1 := tendsto_vnEntropy_mix_id hωX
      have k2 := tendsto_vnEntropy_mix_id hωY
      have k3 := tendsto_vnEntropy_mix_id hω.psd
      simp only [← ent_eq] at k1 k2 k3
      exact ((k1.add k2).sub k3).const_mul 2
    have h3 : Filter.Tendsto (fun k => ‖((W (ε k) - WX (ε k) ⊗ₖ WY (ε k)) * U).trace‖ ^ 2)
        Filter.atTop (nhds (‖((ω - matPtrace2 ω ⊗ₖ matPtrace1 ω) * U).trace‖ ^ 2)) := by
      have hc : Continuous fun t => ‖((W t - WX t ⊗ₖ WY t) * U).trace‖ ^ 2 := by
        have c1 : Continuous W := by fun_prop
        have c2 : Continuous WX := by fun_prop
        have c3 : Continuous WY := by fun_prop
        have c4 : Continuous fun t => WX t ⊗ₖ WY t := by
          refine continuous_matrix fun p q => ?_
          exact (c2.matrix_elem p.1 q.1).mul (c3.matrix_elem p.2 q.2)
        exact (((c1.sub c4).matrix_mul continuous_const).matrix_trace.norm).pow 2
      have h := (hc.tendsto 0).comp hε
      have e0 : W 0 = ω := by simp [W]
      have e1 : WX 0 = matPtrace2 ω := by simp [WX]
      have e2 : WY 0 = matPtrace1 ω := by simp [WY]
      rw [e0, e1, e2] at h
      exact h
    rw [trace_mul_comm]
    exact le_of_tendsto_of_tendsto' h3 h2 h1
  have h0 := (sq_nonneg _).trans (key 1 (one_mem _))
  rw [← Real.sqrt_le_sqrt_iff h0, Real.sqrt_sq (trNorm_nonneg _)]
  exact trNorm_le_of_forall_unitary fun U hU => Real.le_sqrt_of_sq_le (key U hU)

end Products

section Defect
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]
  [∀ i, DecidableEq (R i)] {A B C D K S : Finset ι} {i : ι} {ρ σ : Matrix (Joint R) (Joint R) ℂ}

/-- The product of the reductions to `A` and to `C`, on the registers in `A ∪ C`. -/
def margProd (A C : Finset ι) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    Matrix (Part R (A ∪ C)) (Part R (A ∪ C)) ℂ :=
  of fun x y => marg A ρ (restrict₂ subset_union_left x) (restrict₂ subset_union_left y) *
    marg C ρ (restrict₂ subset_union_right x) (restrict₂ subset_union_right y)

/-- The trace defect `def(ρ) = ‖ρ_{AC} - ρ_A ⊗ ρ_C‖₁` of Eq. (155), unhalved. -/
def traceDefect (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι) : ℝ :=
  trNorm (marg (A ∪ C) ρ - margProd A C ρ)

omit [Fintype ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem restrict₂_join_left (hd : Disjoint A C) (hS : A ∪ C = S) (h : A ⊆ S)
    (p : Part R A × Part R C) : restrict₂ h (join hd hS p) = p.1 :=
  funext fun i => join_apply_left hd hS p.1 p.2 i.2 (h i.2)

omit [Fintype ι] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem restrict₂_join_right (hd : Disjoint A C) (hS : A ∪ C = S) (h : C ⊆ S)
    (p : Part R A × Part R C) : restrict₂ h (join hd hS p) = p.2 :=
  funext fun i => join_apply_right hd hS p.1 p.2 i.2 (h i.2)

omit [∀ i, DecidableEq (R i)] in
theorem margProd_submatrix (hd : Disjoint A C) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    (margProd A C ρ).submatrix (join hd rfl) (join hd rfl) = marg A ρ ⊗ₖ marg C ρ := by
  ext p q
  rw [submatrix_apply, margProd, of_apply, restrict₂_join_left, restrict₂_join_left,
    restrict₂_join_right, restrict₂_join_right, kroneckerMap_apply]

/-- The trace defect in terms of the bipartite reduction `pair`. -/
theorem traceDefect_eq (hd : Disjoint A C) (ρ : Matrix (Joint R) (Joint R) ℂ) :
    traceDefect ρ A C = trNorm (pair hd ρ - marg A ρ ⊗ₖ marg C ρ) := by
  rw [traceDefect, ← trNorm_submatrix (join hd rfl), ← margProd_submatrix hd]
  rfl

theorem traceDefect_nonneg (ρ : Matrix (Joint R) (Joint R) ℂ) (A C : Finset ι) :
    0 ≤ traceDefect ρ A C := trNorm_nonneg _

/-- Pinsker's inequality, Eq. (46), for the mutual information. -/
theorem traceDefect_sq_le (hρ : IsDensity ρ) (hd : Disjoint A C) :
    traceDefect ρ A C ^ 2 ≤ 2 * mi ρ A C := by
  have h := pinsker_prod (hρ.pair hd)
  rwa [matPtrace2_pair, matPtrace1_pair, ent_pair, ← traceDefect_eq hd] at h

theorem traceDefect_le_sqrt (hρ : IsDensity ρ) (hd : Disjoint A C) :
    traceDefect ρ A C ≤ √(2 * mi ρ A C) := Real.le_sqrt_of_sq_le (traceDefect_sq_le hρ hd)

/-- The trace defect of a density is at most two. -/
theorem traceDefect_le_two (hρ : IsDensity ρ) (hd : Disjoint A C) : traceDefect ρ A C ≤ 2 := by
  rw [traceDefect_eq hd]
  exact (hρ.pair hd).trNorm_sub_le ((hρ.marg A).kronecker (hρ.marg C))

/-- Discarding registers does not increase the trace defect. -/
theorem traceDefect_mono {A' C' : Finset ι} (hd : Disjoint A C) (hA : A' ⊆ A) (hC : C' ⊆ C)
    (ρ : Matrix (Joint R) (Joint R) ℂ) : traceDefect ρ A' C' ≤ traceDefect ρ A C := by
  have h : A' ∪ C' ⊆ A ∪ C := union_subset_union hA hC
  have hd' : Disjoint (A \ A') (C \ C') := hd.mono sdiff_subset sdiff_subset
  have hAC : ∀ {j}, j ∈ A → j ∉ C := fun h1 h2 => disjoint_left.mp hd h1 h2
  have hT : A \ A' ∪ C \ C' = (A ∪ C) \ (A' ∪ C') := by
    ext j
    have h1 : j ∈ A → j ∉ C := hAC
    have h2 := @hA j
    have h3 := @hC j
    simp only [mem_union, mem_sdiff]
    tauto
  have key : margSub h (margProd A C ρ) = margProd A' C' ρ := by
    have e1 : ∀ (x : Part R (A' ∪ C')) z, restrict₂ (subset_union_left : A ⊆ A ∪ C)
        (join disjoint_sdiff (union_sdiff_of_subset h) (x, join hd' hT z)) =
          join disjoint_sdiff (union_sdiff_of_subset hA) (restrict₂ subset_union_left x, z.1) := by
      intro x z
      funext ⟨j, hj⟩
      by_cases hj' : j ∈ A'
      · rw [join_apply_left _ _ _ _ hj']
        exact join_apply_left disjoint_sdiff (union_sdiff_of_subset h) x _ (mem_union_left _ hj')
          (mem_union_left _ hj)
      · have h1 : j ∈ A \ A' := mem_sdiff.mpr ⟨hj, hj'⟩
        have h2 : j ∈ (A ∪ C) \ (A' ∪ C') := hT ▸ mem_union_left _ h1
        rw [join_apply_right _ _ _ _ h1]
        exact (join_apply_right disjoint_sdiff (union_sdiff_of_subset h) x _ h2
          (mem_union_left _ hj)).trans (join_apply_left hd' hT z.1 z.2 h1 h2)
    have e2 : ∀ (x : Part R (A' ∪ C')) z, restrict₂ (subset_union_right : C ⊆ A ∪ C)
        (join disjoint_sdiff (union_sdiff_of_subset h) (x, join hd' hT z)) =
          join disjoint_sdiff (union_sdiff_of_subset hC) (restrict₂ subset_union_right x, z.2) := by
      intro x z
      funext ⟨j, hj⟩
      by_cases hj' : j ∈ C'
      · rw [join_apply_left _ _ _ _ hj']
        exact join_apply_left disjoint_sdiff (union_sdiff_of_subset h) x _ (mem_union_right _ hj')
          (mem_union_right _ hj)
      · have h1 : j ∈ C \ C' := mem_sdiff.mpr ⟨hj, hj'⟩
        have h2 : j ∈ (A ∪ C) \ (A' ∪ C') := hT ▸ mem_union_right _ h1
        rw [join_apply_right _ _ _ _ h1]
        exact (join_apply_right disjoint_sdiff (union_sdiff_of_subset h) x _ h2
          (mem_union_right _ hj)).trans (join_apply_right hd' hT z.1 z.2 h1 h2)
    ext x y
    rw [margSub, ptr_apply, ← (join hd' hT).sum_comp, Fintype.sum_prod_type]
    simp only [margProd, of_apply, e1, e2]
    rw [← margSub_marg hA, ← margSub_marg hC, margSub, margSub, ptr_apply, ptr_apply, sum_mul_sum]
  rw [traceDefect, traceDefect, ← key, ← margSub_marg h, ← map_sub]
  exact trNorm_ptr_le _ _

/-- A small trace defect bounds the mutual information, with the dimension of one end only. -/
theorem mi_le_of_traceDefect (hρ : IsDensity ρ) (hd : Disjoint A C) {u : ℝ}
    (hu : traceDefect ρ A C / 2 ≤ u) :
    mi ρ A C ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  have h := condEnt_continuity (hρ.pair hd) ((hρ.marg A).kronecker (hρ.marg C)) (u := u)
    (by rwa [← traceDefect_eq hd])
  have e : matPtrace1 (marg A ρ ⊗ₖ marg C ρ) = marg C ρ := by
    have := matPtrace1_matKron (marg A ρ) (marg C ρ)
    rw [(hρ.marg A).tr, one_smul] at this
    exact this
  rw [matPtrace1_pair, ent_pair, e, ent_kronecker (hρ.marg A) (hρ.marg C), log_card_part hρ] at h
  have h1 := (abs_le.mp h).1
  rw [mi, H, H, H]
  rw [H] at h1
  linarith

/-- Pinsker's inequality given classical registers, for the mean trace defect. -/
theorem sum_probOn_mul_traceDefect_le (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ)
    (hd : Disjoint A C) :
    ∑ r, probOn K r ρ * traceDefect (condOn K r ρ) A C ≤ √(2 * cmi ρ A C K) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun r _ => probOn_nonneg hρ r)
    (sum_probOn hρ K) (fun r _ => traceDefect_nonneg _ A C) 2).trans ?_
  rw [cmi_classical hρ hK, mul_sum]
  refine sum_le_sum fun r _ => ?_
  by_cases h : probOn K r ρ = 0
  · rw [h, zero_mul, zero_mul, mul_zero]
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (traceDefect_sq_le (isDensity_condOn hρ h) hd)
      (probOn_nonneg hρ r)

/-- A small mean trace defect given classical registers bounds the conditional mutual information,
with the dimension of one end only. -/
theorem cmi_le_of_sum_traceDefect (hρ : IsDensity ρ) (hK : ∀ i ∈ K, Classical i ρ)
    (hd : Disjoint A C) {u : ℝ} (hu : (∑ r, probOn K r ρ * traceDefect (condOn K r ρ) A C) / 2 ≤ u) :
    cmi ρ A C K ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  set L := ∑ i ∈ A, Real.log (Fintype.card (R i))
  have hL : 0 ≤ L := sum_log_card_nonneg A
  have h1 : cmi ρ A C K ≤
      ∑ r, probOn K r ρ * (2 * (1 + L) * √(traceDefect (condOn K r ρ) A C / 2)) := by
    rw [cmi_classical hρ hK]
    refine sum_le_sum fun r _ => ?_
    by_cases h : probOn K r ρ = 0
    · rw [h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (mi_le_of_traceDefect (isDensity_condOn hρ h) hd le_rfl)
        (probOn_nonneg hρ r)
  have h2 : ∑ r, probOn K r ρ * √(traceDefect (condOn K r ρ) A C / 2) ≤ √u := by
    refine Real.le_sqrt_of_sq_le ?_
    refine (Real.pow_arith_mean_le_arith_mean_pow univ _ _ (fun r _ => probOn_nonneg hρ r)
      (sum_probOn hρ K) (fun r _ => Real.sqrt_nonneg _) 2).trans (le_trans (le_of_eq ?_) hu)
    rw [sum_div]
    exact sum_congr rfl fun r _ => by
      rw [Real.sq_sqrt (div_nonneg (traceDefect_nonneg _ _ _) zero_le_two), mul_div_assoc]
  refine h1.trans ?_
  have h3 : ∑ r, probOn K r ρ * (2 * (1 + L) * √(traceDefect (condOn K r ρ) A C / 2)) =
      2 * (1 + L) * ∑ r, probOn K r ρ * √(traceDefect (condOn K r ρ) A C / 2) := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [h3]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Pinsker's inequality given one classical register, for the mean trace defect. -/
theorem sum_probAt_mul_traceDefect_le (hρ : IsDensity ρ) (hi : Classical i ρ) (hd : Disjoint A C) :
    ∑ r, probAt i r ρ * traceDefect (condAt i r ρ) A C ≤ √(2 * cmi ρ A C {i}) :=
  le_trans (le_of_eq ((letter i).sum_comp fun r =>
      probOn {i} r ρ * traceDefect (condOn {i} r ρ) A C))
    (sum_probOn_mul_traceDefect_le hρ hi.singleton hd)

/-- The version of `cmi_le_of_sum_traceDefect` for one classical register. -/
theorem cmi_singleton_le_of_sum_traceDefect (hρ : IsDensity ρ) (hi : Classical i ρ)
    (hd : Disjoint A C) {u : ℝ} (hu : (∑ r, probAt i r ρ * traceDefect (condAt i r ρ) A C) / 2 ≤ u) :
    cmi ρ A C {i} ≤ 2 * (1 + ∑ i ∈ A, Real.log (Fintype.card (R i))) * √u := by
  refine cmi_le_of_sum_traceDefect hρ hi.singleton hd ?_
  rwa [← (letter i).sum_comp fun r => probOn {i} r ρ * traceDefect (condOn {i} r ρ) A C]

end Defect

/-! ### Comparison with other files -/

section Bridges

/-- For spins of equal dimension `place` is the embedding of `GibbsDepth.Support`. -/
theorem place_eq_embed {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (Z : Finset V)
    (M : Matrix (Z → Fin q) (Z → Fin q) ℂ) : place (R := fun _ : V => Fin q) Z M = embed Z M := by
  ext i j
  rw [place_apply, embed_apply]
  rfl

/-- The trace defect as defined for Section 10. -/
theorem defect_pair {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A C : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ} (hρ : IsDensity ρ)
    (hd : Disjoint A C) : defect (pair hd ρ) = traceDefect ρ A C := by
  rw [traceDefect_eq hd, defect, prodMarg, (hρ.pair hd).tr, matPtrace2_pair, matPtrace1_pair, inv_one,
    one_smul]

/-- A unitary supported on `D` does not change the entropy of a region that contains `D` or is disjoint
from it. -/
theorem H_conj_of_supportedOn {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]
    {A D : Finset V} {U : Op V q} (hU : U ∈ unitary (Op V q)) (hD : SupportedOn D U)
    (h : D ⊆ A ∨ Disjoint A D) (ρ : Op V q) :
    H (R := fun _ : V => Fin q) (U * ρ * Uᴴ) A = H (R := fun _ : V => Fin q) ρ A := by
  obtain ⟨M, rfl⟩ := hD.exists_embed
  rw [← place_eq_embed]
  exact H_unitary (embed_mem_unitary_iff.mp hU) h ρ

/-- The mean trace defect given classical registers, as the sum over unnormalized states that is used
in Section 10. -/
theorem sum_defect_blockOn {ι : Type} [Fintype ι] [DecidableEq ι] {R : ι → Type} [∀ i, Fintype (R i)]
    [∀ i, DecidableEq (R i)] {A C K : Finset ι} {ρ : Matrix (Joint R) (Joint R) ℂ}
    (hρ : IsDensity ρ) (hd : Disjoint A C) :
    ∑ r, defect (pair hd (blockOn K r ρ)) =
      ∑ r, probOn K r ρ * traceDefect (condOn K r ρ) A C := by
  refine sum_congr rfl fun r _ => ?_
  rw [← probOn_smul_condOn hρ, map_smul]
  by_cases h : probOn K r ρ = 0
  · rw [h, Complex.ofReal_zero, zero_smul, zero_mul, defect, prodMarg, trace_zero, _root_.inv_zero,
      zero_smul, sub_zero, (trNorm_eq_zero_iff _).mpr rfl]
  · have hc : (probOn K r ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    have hs : ∀ X : Matrix (Part R A × Part R C) (Part R A × Part R C) ℂ,
        prodMarg ((probOn K r ρ : ℂ) • X) = (probOn K r ρ : ℂ) • prodMarg X := fun X => by
      rw [prodMarg, prodMarg, trace_smul, matPtrace2_smul, matPtrace1_smul, smul_kronecker,
        kronecker_smul, smul_smul, smul_smul, smul_smul, smul_eq_mul]
      congr 1
      by_cases hX : trace X = 0
      · rw [hX]; simp
      · field_simp
    rw [defect, hs, ← smul_sub, trNorm_smul, ← defect, defect_pair (isDensity_condOn hρ h) hd,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (probOn_nonneg hρ r)]

end Bridges

end Reg

end GibbsDepth
