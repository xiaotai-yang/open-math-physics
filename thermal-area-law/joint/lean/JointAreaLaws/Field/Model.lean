import JointAreaLaws.Field.Place

/-! The same expression for the full energy works for every pattern of removals. In particular the branch without removals is independent of all field choices. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Step Channel Cells Stitch Search
variable {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

structure Line (I X Y Z : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] where
  p : Perm I
  site : I → Op (X × Y × Z)
  edge : I → Op (Z × Y)
  good : ∀ i,(site i).IsHermitian
  adj : ∀ i,(edge i).IsHermitian

omit [Fintype X] [DecidableEq X] in
theorem sum_h {J : Type} (s : Finset J) (M : J → Op X) (h : ∀ i,(M i).IsHermitian) :
    (∑ i ∈ s,M i).IsHermitian := by
  rw [IsHermitian,conjTranspose_sum]
  exact sum_congr rfl fun i _ => (h i).eq

theorem bonds_h (p : Perm I) {B : I → Op (Z × Y)} (h : ∀ i,(B i).IsHermitian) :
    (bonds X p B).IsHermitian := by
  apply embed_hermitian
  exact sum_h _ _ fun i => by rw [Replica.single_map];exact embed_hermitian _ (h i)

def Legal (P : I → Pair Y Z) := ∀ i,(P i).herm
def Bounded (P : I → Pair Y Z) (b : ℝ) := ∀ i,(P i).small b

namespace Line
variable (H : Line I X Y Z) (soft : Bool) (P : I → Pair Y Z)

def shifted (i : I) := H.edge i + combine (P i).R ((P (H.p i)).first soft (H.site (H.p i)))
def charge (i : I) := (P i).gain soft (H.site i)
def keep (F : Finset I) (i : I) :=
  if i ∈ F then (P i).deleted soft (H.site i) else H.site i
def matrix (F : Finset I) :=
  bonds X H.p H.edge + ∑ i,oneFactor i (H.keep soft P F i)
def base := bonds X H.p H.edge + ∑ i,oneFactor i (H.site i)

theorem empty : H.matrix soft P ∅ = H.base := by simp [matrix,keep,base]

theorem unchanged {i : I} {F : Finset I} (hi : i ∉ F) (U : Pair Y Z) :
    H.matrix soft (Function.update P i U) F = H.matrix soft P F := by
  rw [matrix,matrix];congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j;simp [keep,hi]
  simp [keep,h]

theorem shifted_eq :
    bonds X H.p (H.shifted soft P) = bonds X H.p H.edge +
      ∑ i,oneFactor i ((P i).deleted soft (H.site i)) := by
  let U := fun i => (P i).first soft (H.site i)
  let V := fun i => (P i).R
  have he : bonds X H.p (H.shifted soft P) = bonds X H.p H.edge +
      bonds X H.p (fun i => combine (V i) (U (H.p i))) := by
    simp only [bonds,shifted,U,V,factor_add,sum_add_distrib,map_add]
  rw [he,bonds_combine];rfl

theorem decompose (F : Finset I) :
    H.matrix soft P F = bonds X H.p (H.shifted soft P) +
      ∑ i ∈ Fᶜ,oneFactor i (H.charge soft P i) := by
  rw [shifted_eq,add_assoc,show Fᶜ = univ.filter (fun i => i ∉ F) by ext;simp,
    sum_filter,← sum_add_distrib,matrix]
  congr 1;refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ F
  · simp [hi,keep]
  simp only [keep,charge,Pair.gain,hi,not_false_eq_true,if_true,if_false,← factor_add,add_sub_cancel]

variable {P}

theorem matrix_h (hp : Legal P) (F : Finset I) : (H.matrix soft P F).IsHermitian := by
  refine (bonds_h _ H.adj).add (sum_h _ _ fun i => ?_)
  rw [Replica.single_map];apply embed_hermitian
  unfold keep;split
  · exact (hp i).deleted _ _
  exact H.good i

def energy (hp : Legal P) (F : Finset I) := Energy.ofHermitian _ (H.matrix_h soft hp F)

def tag (hp : Legal P) (i : I) :=
  Energy.ofHermitian _ ((H.good i).sub ((hp i).deleted soft (H.site i)))

theorem energy_mat (hp : Legal P) (F : Finset I) :
    (H.energy soft hp F).mat = H.matrix soft P F := Energy.ofHermitian_mat _ _
omit [Fintype I] [DecidableEq I] in
theorem tag_mat (hp : Legal P) (i : I) :
    (H.tag soft hp i).mat = H.charge soft P i := Energy.ofHermitian_mat _ _

theorem total_eq (hp : Legal P) (F : Finset I) :
    (H.energy soft hp F).mat = Process.totals (bonds X H.p (H.shifted soft P)) (H.tag soft hp) F := by
  simp only [energy_mat,Process.totals,tag_mat,decompose]

theorem bare (hp : Legal P) : (H.energy soft hp ∅).mat = H.base := by rw [energy_mat,empty]

variable [Nonempty X] [Nonempty Y] [Nonempty Z]

omit [Fintype I] [DecidableEq I] in
theorem tag_pos (hp : Legal P) (i : I) : 0 ≤ (H.tag true hp i).mat := by
  rw [tag_mat];exact (hp i).positive (H.good i)

end Line


end JointAreaLaws.Field
