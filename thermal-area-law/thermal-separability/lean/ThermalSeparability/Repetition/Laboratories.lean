import ThermalSeparability.Repetition.Emit

/-! Iterating two independent local insertions produces a product across
whole laboratories even when their successive emissions are correlated. -/
noncomputable section
namespace ThermalSeparability.Repetition
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Transfer
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {U V A B E F : Type}
  [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F]

def layout (U V A B E F : Type) :
    ((U × V) × (A × B)) × (E × F) ≃ ((U × A) × E) × ((V × B) × F) :=
  ((weave U A V B).prodCongr (Equiv.refl (E × F))).trans (weave (U × A) E (V × B) F)

theorem pair_rims (P : Op (U × E)) (Q : Op (V × F)) :
    renameOp (layout U V A B E F) (rims U A E P ⊗ₖ rims V B F Q) =
    rims (U × V) (A × B) (E × F) (together P Q) := by
  ext ⟨⟨⟨i,k⟩,⟨a,b⟩⟩,⟨s,t⟩⟩ ⟨⟨⟨j,l⟩,⟨c,d⟩⟩,⟨x,y⟩⟩ : 1
  change P (i,s) (j,x) * (1:Op A) a c * (Q (k,t) (l,y) * (1:Op B) b d) =
    P (i,s) (j,x) * Q (k,t) (l,y) * (1:Op (A × B)) (a,b) (c,d)
  simp only [one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem pair_tail (X : Op (A × E)) (Y : Op (B × F)) :
    renameOp (layout U V A B E F) (tailOp U A E X ⊗ₖ tailOp V B F Y) =
    tailOp (U × V) (A × B) (E × F) (together X Y) := by
  ext ⟨⟨⟨i,k⟩,⟨a,b⟩⟩,⟨s,t⟩⟩ ⟨⟨⟨j,l⟩,⟨c,d⟩⟩,⟨x,y⟩⟩ : 1
  change X (a,s) (c,x) * (1:Op U) i j * (Y (b,t) (d,y) * (1:Op V) k l) =
    X (a,s) (c,x) * Y (b,t) (d,y) * (1:Op (U × V)) (i,k) (j,l)
  simp only [one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem pair_emit (P : Op (U × E)) (Q : Op (V × F)) (X : Op (A × E)) (Y : Op (B × F)) :
    renameOp (layout U V A B E F) (emit P X ⊗ₖ emit Q Y) =
      emit (together P Q) (together X Y) := by
  rw [emit,emit,mul_kronecker_mul,mul_kronecker_mul,← conjTranspose_kronecker,map_mul,
    map_mul,embed_star,pair_rims,pair_tail]
  rfl

omit [Fintype U] [Fintype V] [Fintype A] [Fintype B] [Fintype E] [Fintype F]
  [DecidableEq U] [DecidableEq V] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq F] in
theorem pair_test (T : Op (A × B)) (G : Op (U × V)) (Z : Op (E × F)) :
    (together (together G T) Z).submatrix
      (layout U V A B E F) (layout U V A B E F) = (G ⊗ₖ T) ⊗ₖ Z := by
  ext ⟨⟨⟨u,v⟩,⟨a,b⟩⟩,⟨c,d⟩⟩ ⟨⟨⟨i,j⟩,⟨k,l⟩⟩,⟨s,t⟩⟩ : 1
  rfl

variable {P : Op (U × E)} {Q : Op (V × F)}

theorem advance (hP : matPtrace1 (Pᴴ*P) = 1) (hQ : matPtrace1 (Qᴴ*Q) = 1)
    (α : State (A × E)) (β : State (B × F))
    (σ : State (U × V)) (T : Op (A × B)) (Z : Op (E × F)) :
    ((α.prod β).mean (together T (score σ (together P Q) Z))) =
    (((outputState hP α).prod (outputState hQ β)).mean (together (together σ.mat T) Z)) := by
  let e := layout U V A B E F
  rw [← State.relabel_mean _ e (together _ Z),State.mean,State.mean,
    State.relabel_mat,State.prod_mat,State.prod_mat,output_mat,output_mat]
  change trace (_ * _) =
    trace (renameOp e (emit P α.mat ⊗ₖ emit Q β.mat) * _)
  unfold e
  rw [pair_emit,pair_test,trace_emit]
  rw [← trace_relabel (weave A E B F),← submatrix_mul_equiv _ _ _ (weave A E B F)]
  rfl

theorem finish_mean (α : State (A × E)) (β : State (B × F)) (T : Op (A × B)) :
    (α.prod β).mean (together T (1:Op (E × F))) =
      ((left α).prod (left β)).mean T := by
  rw [← (α.prod β).relabel_mean (weave A E B F) (together T (1 : Op (E × F)))]
  change (regroup (α.prod β)).mean (fstOp _ _ T) = _
  rw [mean_fst,State.mean,independent_regroup]
  rfl

theorem simulate (hP : matPtrace1 (Pᴴ*P) = 1) (hQ : matPtrace1 (Qᴴ*Q) = 1)
    (σ : State (U × V)) (m : ℕ) {n : ℕ} {T : Op (A × B)}
    (hT : Copies σ.mat n T) (α : State (A × E)) (β : State (B × F)) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : DecidableEq I) (_ : DecidableEq J)
      (τ : State I) (ω : State J) (L : Op (I × J)),
      Copies σ.mat (n+m) L ∧
      (α.prod β).mean (together T ((score σ (together P Q))^[m] 1)) = (τ.prod ω).mean L := by
  induction m generalizing A B n with
  | zero =>
    exact ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,left α,left β,T,hT,
      finish_mean α β T⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply',advance hP hQ]
    simpa only [show n+(m+1) = n+1+m by omega] using
      ih hT.next (outputState hP α) (outputState hQ β)

end ThermalSeparability.Repetition
