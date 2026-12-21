import ThermalSeparability.Powers.Tiling
import ThermalSeparability.Quantum.Processing

/-! Extending a support by a spectator, either including or excluding it.
A block identity reduces all inclusion and commutation checks to the
original system. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [Nonempty A] [Nonempty B] [Nonempty C]


namespace Site

def allRight (A B : Type) [Nonempty A] [Nonempty B] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] : Site (A × B) where
  L := B
  R := A
  split := Equiv.prodComm B A

def add (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (P : Site B) : Site (A × B) where
  L := A × P.L
  R := P.R
  split := (Equiv.prodAssoc A P.L P.R).trans ((Equiv.refl _).prodCongr P.split)

def skip (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (P : Site B) : Site (A × B) where
  L := P.L
  R := A × P.R
  split :=
    { toFun := fun x => (x.2.1,P.split (x.1,x.2.2))
      invFun := fun x => ((P.split.symm x.2).1,x.1,(P.split.symm x.2).2)
      left_inv := by rintro ⟨x,a,y⟩;simp
      right_inv := by rintro ⟨a,x⟩;simp }

def piece (M : Op (A × B)) (a b : A) : Op B := M.submatrix (Prod.mk a) (Prod.mk b)

variable (P : Site B)

theorem allRight_inc (X : Op B) : (allRight A B).inc X = sndOp A B X := rfl

theorem allRight_red (ρ : State (A × B)) : ((allRight A B).red ρ).mat = (right ρ).mat := by
  apply State.mat_ext
  intro M
  rw [← Site.mean,allRight_inc,mean_snd];rfl

omit [Nonempty B] in
theorem add_piece (M : Op (A × P.L)) (a b : A) :
    piece ((add A P).inc M) a b = P.inc (piece M a b) := rfl

omit [Nonempty B] in
theorem add_apply (M : Op (A × P.L)) (a b : A) (i j : B) :
    (add A P).inc M (a,i) (b,j) = M (a,(P.split.symm i).1) (b,(P.split.symm j).1) *
    (1 : Op P.R) (P.split.symm i).2 (P.split.symm j).2 := rfl

omit [Nonempty B] in
theorem add_snd (M : Op P.L) :
    (add A P).inc (sndOp A P.L M) = sndOp A B (P.inc M) := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  rw [add_apply,snd_eq,snd_eq]
  simp only [kroneckerMap_apply,mul_assoc]
  rfl

omit [Nonempty B] in
theorem skip_inc (M : Op P.L) :
    (skip A P).inc M = sndOp A B (P.inc M) := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  rw [snd_eq,kroneckerMap_apply]
  change M (P.split.symm i).1 (P.split.symm j).1 *
    (1:Op (A × P.R)) (a,(P.split.symm i).2) (b,(P.split.symm j).2) =
    (1:Op A) a b * (M (P.split.symm i).1 (P.split.symm j).1 *
      (1 : Op P.R) (P.split.symm i).2 (P.split.symm j).2)
  simp only [one_apply,Prod.mk.injEq]
  split_ifs <;> simp <;> tauto

omit [Nonempty B] in
theorem skip_before : (skip A P).Before (add A P) :=
  fun M => ⟨sndOp _ _ M,(P.add_snd M).trans (P.skip_inc M).symm⟩

omit [Nonempty B] in
theorem skip_red (ρ : State (A × B)) :
    ((skip A P).red ρ).mat = (P.red (right ρ)).mat := by
  apply State.mat_ext;intro M
  rw [← Site.mean,skip_inc,mean_snd]
  exact P.mean _ _

omit [Nonempty B] in
theorem in_add {X : Op (A × B)}
    (h : ∀ a b, P.Contains (piece X a b)) : (add A P).Contains X := by
  choose N hN using h
  let M : Op (A × P.L) := Matrix.of fun i j => N i.1 j.1 i.2 j.2
  refine ⟨M,?_⟩
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  exact congrArg (fun L : Op B => L i j) (hN a b)

variable {P Q : Site B} {X : Op B}

omit [Nonempty B] in
theorem Before.add (h : P.Before Q) : (Site.add A P).Before (Site.add A Q) := by
  intro M
  apply in_add
  intro a b
  rw [add_piece]
  exact h _

omit [Nonempty B] in
theorem Before.skip (h : P.Before Q) : (Site.skip A P).Before (Site.skip A Q) := by
  intro M
  obtain ⟨N,hN⟩ := h M
  exact ⟨N,by rw [skip_inc,skip_inc,hN]⟩

omit [Nonempty B] in
theorem Contains.snd (h : P.Contains X) : (skip A P).Contains (sndOp A B X) := by
  obtain ⟨N,rfl⟩ := h
  exact ⟨N,skip_inc _ _⟩

omit [Nonempty B] [Nonempty A] in
theorem piece_snd (X : Op B) (Y : Op (A × B)) (a b : A) :
    piece (sndOp A B X * Y) a b = X * piece Y a b ∧
      piece (Y * sndOp A B X) a b = piece Y a b * X := by
  constructor <;> ext i j : 1 <;>
    simp [piece,Matrix.mul_apply,snd_eq,Fintype.sum_prod_type,kroneckerMap_apply,
      one_apply,ite_mul,mul_ite]

omit [Nonempty B] in
theorem Outside.add (h : P.Outside X) : (Site.add A P).Outside (sndOp A B X) := by
  intro M
  change sndOp A B X * _ = _ * sndOp A B X
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  have e := piece_snd X ((Site.add A P).inc M) a b
  exact congrArg (fun N : Op B => N i j)
    (e.1.trans ((h (piece M a b)).eq.trans e.2.symm))

def expand (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (P : Site B) :
    Cut (A × B) := ⟨skip A P,add A P,P.skip_before⟩

end Site
end ThermalSeparability.Powers
