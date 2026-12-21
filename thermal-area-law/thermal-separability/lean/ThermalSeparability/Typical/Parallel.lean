import ThermalSeparability.Typical.Comparison

/-! Parallel copies in arbitrary tensor coordinates. The split is
identified on indices, so all marginal and inclusion statements hold
for any choice of eigenbases. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

open JointAreaLaws.Lower
variable {F G : Type} [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]
  {m : ℕ} {P : Powers.Site A} {Q : Powers.Site B} {e : B ≃ (Fin m → A)}


def parallel (m : ℕ) (P : Powers.Site A) : Powers.Site (Fin m → A) where
  L := Fin m → P.L
  R := Fin m → P.R
  split := (Decode.together _ _ _).trans (Decode.copies _ P.split)

structure Parallel (P : Powers.Site A) (Q : Powers.Site B) (e : B ≃ (Fin m → A)) where
  l : Q.L ≃ (Fin m → P.L)
  r : Q.R ≃ (Fin m → P.R)
  coord : ∀ x y i, e (Q.split (x,y)) i = P.split (l x i,r y i)

def parallelProof (m : ℕ) (P : Powers.Site A) :
    Parallel P (parallel m P) (Equiv.refl _) where
  l := Equiv.refl _
  r := Equiv.refl _
  coord _ _ _ := rfl

def zip (c : B ≃ (Fin m → A)) (d : G ≃ (Fin m → F)) : (B × G) ≃ (Fin m → A × F) :=
  (c.prodCongr d).trans (Decode.together _ _ _)

namespace Parallel
variable (v : Parallel P Q e)

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
def add {F G : Type} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype G] [DecidableEq G]
    [Nonempty G] (v : Parallel P Q e) (c : G ≃ (Fin m → F)) :
    Parallel (P.add F) (Q.add G) (zip c e) where
  l := zip c v.l
  r := v.r
  coord x y i := Prod.ext rfl (v.coord x.2 y i)

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
def skip {F G : Type} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype G] [DecidableEq G]
    [Nonempty G] (v : Parallel P Q e) (c : G ≃ (Fin m → F)) :
    Parallel (P.skip F) (Q.skip G) (zip c e) where
  l := v.l
  r := zip c v.r
  coord x y i := Prod.ext rfl (v.coord x y.2 i)

theorem red (v : Parallel P Q e) (ρ : State A) {σ : State B}
    (he : ((many m ρ).relabel e).mat = σ.mat) :
    ((many m (P.red ρ)).relabel v.l).mat = (Q.red σ).mat := by
  rw [State.relabel_mat,Q.red_mat,←he,State.relabel_mat,many,many,
    Decode.ensemble_mat,Decode.ensemble_mat,P.red_mat]
  ext a b : 1
  change ∏ i, (∑ y, ρ.mat (P.split (v.l a i,y)) (P.split (v.l b i,y))) =
    ∑ y, ∏ i, ρ.mat (e (Q.split (a,y)) i) (e (Q.split (b,y)) i)
  rw [Fintype.prod_sum (κ:= fun _ => P.R)
    (fun i y => ρ.mat (P.split (v.l a i,y)) (P.split (v.l b i,y)))]
  simp only [v.coord]
  exact (v.r.sum_comp _).symm

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem invert (v : Parallel P Q e) (x : B) (i : Fin m) :
    P.split.symm (e x i) =
      (v.l (Q.split.symm x).1 i,v.r (Q.split.symm x).2 i) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Q.split.surjective x
  rw [v.coord,Q.split.symm_apply_apply,P.split.symm_apply_apply]

theorem tensor_inc (v : Parallel P Q e) (M : Fin m → Op P.L) :
    renameOp e (tensor fun i => P.inc (M i)) = Q.inc (renameOp v.l (tensor M)) := by
  ext x y : 1
  change (∏ i, M i (P.split.symm (e x i)).1 (P.split.symm (e y i)).1 *
    (1:Op P.R) (P.split.symm (e x i)).2 (P.split.symm (e y i)).2) =
    (∏ i, M i (v.l (Q.split.symm x).1 i) (v.l (Q.split.symm y).1 i)) *
      (1:Op Q.R) (Q.split.symm x).2 (Q.split.symm y).2
  have h (x y : Q.R) : (∏ i, (1:Op P.R) (v.r x i) (v.r y i)) = (1:Op Q.R) x y := by
    change tensor (fun _ : Fin m => (1:Op P.R)) (v.r x) (v.r y) = _
    simp only [tensor_one,one_apply,Equiv.apply_eq_iff_eq]
  rw [prod_mul_distrib,←h]
  congr 1 <;> apply prod_congr rfl <;> intro i hi <;> rw [v.invert,v.invert]

theorem matrix_unit (v : Parallel P Q e) (a b : Q.L) :
    Q.inc (Matrix.single a b 1) =
      renameOp e (tensor fun i => P.inc (Matrix.single (v.l a i) (v.l b i) 1)) := by
  rw [v.tensor_inc]
  congr 1
  ext x y : 1
  change Matrix.single a b (1:ℂ) x y =
    ∏ i, Matrix.single (v.l a i) (v.l b i) (1:ℂ) (v.l x i) (v.l y i)
  simp only [single_apply,Fintype.prod_ite_zero,prod_const_one,forall_and,←funext_iff,Equiv.apply_eq_iff_eq]

theorem before {P' : Powers.Site A} {Q' : Powers.Site B}
    (u : Parallel P Q e) (v : Parallel P' Q' e) (k : P.Before P') : Q.Before Q' := by
  intro M
  have atom (a b : Q.L) : ∃ N, Q'.inc N = Q.inc (Matrix.single a b 1) := by
    rw [u.matrix_unit]
    choose N hN using fun i => k (Matrix.single (u.l a i) (u.l b i) 1)
    refine ⟨renameOp v.l (tensor N),?_⟩
    rw [← v.tensor_inc];simp_rw [hN]
  choose N hN using atom
  refine ⟨∑ a, ∑ b, M a b • N a b,?_⟩
  conv_rhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum,map_smul,hN]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [←map_smul,smul_single,smul_eq_mul,mul_one]


end Parallel
end ThermalSeparability.Typical
