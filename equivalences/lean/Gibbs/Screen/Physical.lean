import Gibbs.Screen.Layer

/-! # Pulling the product bound back to a physical subregion -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
lemma distant_test (j : U ⊆ H.sites) (i : I ⊆ U) (y : Y ⊆ U)
    (w : Disjoint M Y) {E : Exterior H.sites S} {G : Op (Bits U)}
    (g : Supported (I ∪ Y) G) :
    FarTest H E (i.trans j) M (view E.m j G) := by
  obtain ⟨A,h⟩ := Central.support g (union_subset i y)
  intro u X
  have v : Disjoint (M \ I) (I ∪ Y) :=
    disjoint_union_right.mpr ⟨sdiff_disjoint,w.mono_left sdiff_subset⟩
  rw [←h,view,StarAlgHom.comp_apply,localOp_trans]
  exact (localOp_disjoint _ u v.symm A X).map _

lemma physical_test (j : U ⊆ H.sites) (i : I ⊆ U) (y : Y ⊆ U)
    (w : Disjoint M Y) {E : Exterior H.sites S} {ρ : State H.Space}
    (r : Extends H E j ρ)
    (v : DistantProduct H E (i.trans j) M δ) (p : 0 ≤ δ)
    {G : Op (Bits U)} (h : G.IsHermitian) (g : Supported (I ∪ Y) G) :
    ProductTest (Marginals.sub ρ j) (localOp i) (reduce (i.trans j) H.target) δ G := by
  let f := view E.m j
  have a := v (f G) (embed_hermitian _ h) (distant_test j i y w g)
  have l : view E.m (i.trans j) = f.comp (localOp i) := by
    exact DFunLike.ext _ _ (fun X => congrArg (leftOp H.Space (Bath E.m)) (localOp_trans i j X).symm)
  have t (X) : (E.energy H.energy).gibbs.mean (f X) = (Marginals.sub ρ j).mean X :=
    (r X).symm.trans (Marginals.sub_test ρ j X).symm
  rw [ProductTest,l,reset_embed,t,t] at a
  exact a.trans (mul_le_mul_of_nonneg_left (embed_norm f _) p)

end Gibbs.Screen
