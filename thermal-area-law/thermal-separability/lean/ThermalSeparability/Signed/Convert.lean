import ThermalSeparability.Signed.Polar

/-!
# Physical restriction converts PPT error to trace error

The signed linear map is used only on a difference of states. The
separable witness in the conclusion is obtained by the true restriction.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A X C G : Type} [Fintype A] [Fintype X] [Fintype C] [Fintype G]
  [DecidableEq A] [DecidableEq X] [DecidableEq C] [DecidableEq G]

def traceVector (C G : Type) [DecidableEq C] [DecidableEq G] (g : G) (i : (C × G) × C) : ℂ :=
  if i.1.1 = i.2 ∧ i.1.2 = g then 1 else 0

def traceChoi (C G : Type) [Fintype G] [DecidableEq C] [DecidableEq G] : Op ((C × G) × C) :=
  ∑ g, ket (traceVector C G g)

omit [Fintype C] in
theorem traceChoi_entry (i j : (C × G) × C) :
    traceChoi C G i j =
      if i.1.1 = i.2 ∧ j.1.1 = j.2 ∧ i.1.2 = j.1.2 then 1 else 0 := by
  simp only [traceChoi,Matrix.sum_apply,ket,vecMulVec_apply,Pi.star_apply,traceVector,
    ite_and,apply_ite star, star_one, star_zero,mul_ite,mul_one,mul_zero]
  by_cases a : i.1.1 = i.2 <;> by_cases b : j.1.1 = j.2 <;>
    simp [a,b,eq_comm]

theorem traceChoi_pos : (traceChoi C G).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef,traceChoi]
  exact sum_nonneg fun _ _ => (ket_psd _).nonneg

theorem traceChoi_trace : matPtrace2 (traceChoi C G) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  simp [matPtrace2,traceChoi_entry,Matrix.one_apply,ite_and,eq_comm]

theorem restrict_link (ρ : State (A × C × G)) :
    link ρ.mat (traceChoi C G) = (pairLeft ρ).mat := by
  ext i j : 1
  simp [link,traceChoi_entry,Fintype.sum_prod_type,ite_and,mul_ite,pairLeft_mat]

def physical (V : Matrix X (C × G) ℂ) : Op (X × C) :=
  gram (Matrix.of fun i j => V i.1 (i.2,j))

omit [Fintype X] [DecidableEq X] in
theorem physical_eq (V : Matrix X (C × G) ℂ) :
    physical V = onReference Vᴴ (traceChoi C G) := by
  ext ⟨x,c⟩ ⟨y,d⟩ : 1
  simp [physical,gram, Matrix.mul_apply,ref_entry,traceChoi_entry,conjTranspose_apply,
    Fintype.sum_prod_type,ite_and,mul_ite,ite_mul]

theorem pairLeft_sep {ρ : State (A × C × G)} (hs : Separable ρ.mat) :
    Separable (pairLeft ρ).mat := by
  let L := read A (Equiv.refl (C × G))
  have ht : products A (C × G) ⊆ L ⁻¹' convexHull ℝ (products A C) := by
    rintro _ ⟨α,β,rfl⟩
    have he : L (α.prod β).mat = (α.prod (left β)).mat := by
      rw [State.prod_mat,State.prod_mat,left_mat]
      ext i j : 1
      simp only [L,read_apply,Equiv.refl_apply,kroneckerMap_apply,matPtrace2,Finset.mul_sum]
    change Separable (L (α.prod β).mat)
    rw [he];exact product_separable _ _
  have he : (pairLeft ρ).mat = L ρ.mat := by ext i j : 1; rw [pairLeft_mat];rfl
  rw [he]
  exact convexHull_min ht ((convex_convexHull ℝ _).linear_preimage L) hs

theorem pairLeft_right (ρ : State (A × C × G)) :
    (right (pairLeft ρ)).mat = (left (right ρ)).mat := by
  ext i j : 1
  simp only [right_mat,left_mat,matPtrace1,matPtrace2,pairLeft_mat]
  exact sum_comm

theorem conversion {ρ : State (A × C × G)} {δ ε : ℝ} (he : 0 < ε)
    (hp : FixedPPT ρ δ) (V : Matrix X (C × G) ℂ) (hv : Vᴴ*V = (right ρ).matᵀ)
    (hd : Comparison (physical V) ε) :
    Approx (pairLeft ρ) (δ + 2*(2*√(4*ε)+ε)) := by
  letI : Nonempty A := (nonempty_state ρ).map Prod.fst
  letI : Nonempty C := (nonempty_state ρ).map fun i => i.2.1
  letI : Nonempty G := (nonempty_state ρ).map fun i => i.2.2
  let S := State.ofMatrix _ (right ρ).psd.transpose (by rw [trace_transpose,State.trace_mat])
  have hs : S.mat = (right ρ).matᵀ := State.ofMatrix_mat _ _ _
  have hρ : (right ρ).mat = S.matᵀ := by rw [hs,transpose_transpose]
  rw [physical_eq] at hd
  have hu := pull_purification V S (hv.trans hs.symm) traceChoi_pos.1 hd
  obtain ⟨T,hT,h⟩ := signed_approx (A := A) _ traceChoi_pos traceChoi_trace he hu
  obtain ⟨τ,hτ,hA,hY,hppt⟩ := hp
  refine ⟨pairLeft τ,pairLeft_sep hτ,?_,?_,?_⟩
  · rw [pairLeft_ref,pairLeft_ref,hA]
  · rw [pairLeft_right,pairLeft_right,left_mat,left_mat,hY]
  have h1 := h ρ hρ
  have h2 := h τ (hY.trans hρ)
  rw [restrict_link] at h1 h2
  rw [tr_reverse] at h2
  have h3 := hT.transfer ρ.psd.1 τ.psd.1 hppt
  linarith only [h1,h2,h3,tr_triangle (pairLeft ρ).mat (link ρ.mat T) (link τ.mat T),
    tr_triangle (pairLeft ρ).mat (link τ.mat T) (pairLeft τ).mat]

end ThermalSeparability
