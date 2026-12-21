import JointAreaLaws.Sharp.Minors

/-! Transport a rank and a residual bound through relabeling and the reassembly of physical slices. -/
noncomputable section
namespace JointAreaLaws
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {ι κ α γ U V : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] {x p b : ℝ}
  {r s : ℕ} {X Y : Op (ι × κ)}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Short.add (h : Short X r) (g : Short Y s) : Short (X+Y) (r+s) := by
  obtain ⟨A,i,L,R,hl,rfl⟩ := h
  obtain ⟨B,j,M,N,hm,rfl⟩ := g
  refine ⟨A ⊕ B,inferInstance,Sum.elim L M,Sum.elim R N,?_,?_⟩
  · rw [Fintype.card_sum];omega
  simp [Fintype.sum_sum_type]

omit [DecidableEq ι] [DecidableEq κ] in
theorem Short.mul (h : Short X r) (g : Short Y s) : Short (X*Y) (r*s) := by
  obtain ⟨A,i,L,R,hl,rfl⟩ := h
  obtain ⟨B,j,M,N,hm,rfl⟩ := g
  refine ⟨A × B,inferInstance,fun a => L a.1 * M a.2,fun a => R a.1 * N a.2,?_,?_⟩
  · rw [Fintype.card_prod];exact Nat.mul_le_mul hl hm
  rw [Matrix.sum_mul];simp only [Matrix.mul_sum,Fintype.sum_prod_type,mul_kronecker_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem Short.sum {I : Type} (T : Finset I) (f : I → Op (ι × κ)) (h : ∀ i,Short (f i) r) :
    Short (∑ i ∈ T,f i) (T.card*r) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simp,by simp⟩
  | insert i S hi ih =>
    rw [card_insert_of_notMem hi,sum_insert hi,Nat.succ_mul,add_comm (S.card*r)]
    exact (h i).add ih

theorem Sparse.relabel (hx : 0 < x) (h : Sparse (1/x) X r b) (e : α ≃ ι) (g : γ ≃ κ) :
    Sparse (1/x) (X.submatrix (Equiv.prodCongr e g) (Equiv.prodCongr e g)) r b := by
  obtain ⟨Y,⟨A,i,L,R,hl,hy⟩,hc⟩ := h
  refine ⟨Y.submatrix (Equiv.prodCongr e g) (Equiv.prodCongr e g),
    ⟨A,i,fun a => (L a).submatrix e e,fun a => (R a).submatrix g g,hl,?_⟩,hc.relabel hx e g⟩
  ext a b;simp [hy,Matrix.sum_apply,kroneckerMap_apply]

theorem Sparse.slice [Nonempty ι] [Nonempty κ] {Z : Op ((ι × U) × (κ × V))}
    (hx : 0 < x) (hx' : x ≤ 1) (h : Sparse (1/x) Z r b) (a d : U × V) :
    Sparse (1/x) (cutSlice Z a d) r b := by
  obtain ⟨Y,⟨A,i,L,R,hl,hy⟩,hc⟩ := h
  refine ⟨cutSlice Y a d,⟨A,i,fun i => JointAreaLaws.slice (L i) a.1 d.1,
    fun i => JointAreaLaws.slice (R i) a.2 d.2,hl,?_⟩,hc.cutSlice hx hx' _ _⟩
  ext i j;simp [hy,cutSlice,JointAreaLaws.slice,Matrix.sum_apply,kroneckerMap_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype U] [Fintype V] in
theorem Short.put (h : Short X r) (a b : U × V) : Short (putSlice a b X) r := by
  obtain ⟨A,i,L,R,hl,rfl⟩ := h
  refine ⟨A,i,fun i => matKron (L i) (Matrix.single a.1 b.1 1),
    fun i => matKron (R i) (Matrix.single a.2 b.2 1),hl,?_⟩
  ext x y
  simp only [putSlice,of_apply,Matrix.sum_apply,kroneckerMap_apply,matKron,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem slices_sum (M : U × V → U × V → Op (ι × κ)) (u v : U × V) :
    cutSlice (∑ a,∑ b,putSlice a b (M a b)) u v = M u v := by
  ext i j
  simp [cutSlice,putSlice,Matrix.sum_apply,Matrix.single_apply,Fintype.sum_prod_type,
    ite_and,mul_ite]

theorem Sparse.collect {Z : Op ((ι × U) × (κ × V))} (hx : 0 < x)
    (h : ∀ u v : U × V, Sparse (1/x) (cutSlice Z u v) r b) :
    Sparse (1/x) Z (Fintype.card (U × V)^2*r) ((Fintype.card (U × V):ℝ)^2*b) := by
  choose M hs hc using h
  refine ⟨∑ u,∑ v,putSlice u v (M u v),?_,?_⟩
  · rw [sq,mul_assoc,← card_univ]
    exact Short.sum _ _ (fun u => Short.sum _ _ (fun v => (hs u v).put u v))
  apply Cheap.restore hx
  intro a d
  have he : cutSlice (Z-∑ u,∑ v,putSlice u v (M u v)) a d =
      cutSlice Z a d - cutSlice (∑ u,∑ v,putSlice u v (M u v)) a d := rfl
  rw [he,slices_sum];exact hc a d

theorem Box.Zones.sparse {D d k : ℕ} {Λ : Box D d} (P : Λ.Zones k)
    (A : Λ.Region) (M : Op Λ.Config) (hx : 0 < x) (hx' : x ≤ 1)
    (h : ∀ a c : Layer P.slabs,Sparse (1/x) (Net.block (M.submatrix P.pack P.pack) a c) r b) :
    Sparse (1/x) (Λ.across A M) (Fintype.card (P.Bad A)^2*r)
      ((Fintype.card (P.Bad A):ℝ)^2*b) := by
  have he : Sparse (1/x) ((Λ.across A M).submatrix (P.cutEquiv A) (P.cutEquiv A))
      (Fintype.card (P.Bad A)^2*r) ((Fintype.card (P.Bad A):ℝ)^2*b) := by
    apply Sparse.collect hx
    intro u v;rw [P.matching_slice A M u v]
    exact ((h _ _).relabel hx (Λ.reverseHalves A P.L) (Λ.reverseHalves Aᶜ P.R)).slice
      hx hx' _ _
  have hh := he.relabel hx (Λ.halves P.L A).symm (Λ.halves P.R Aᶜ).symm
  have hi : ((Λ.across A M).submatrix (P.cutEquiv A) (P.cutEquiv A)).submatrix
      (P.cutEquiv A).symm (P.cutEquiv A).symm = Λ.across A M := by ext i j;simp
  rw [← hi];exact hh


end JointAreaLaws
