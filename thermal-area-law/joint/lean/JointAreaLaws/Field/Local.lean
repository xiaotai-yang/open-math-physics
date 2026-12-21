import JointAreaLaws.Field.Model

/-! Boundary shifts change only the two endpoint gates of a tag and preserve its interior link list. -/
noncomputable section
namespace JointAreaLaws.Field
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Step Channel Cells Stitch Search
variable {A B Y Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {k : ℕ} {W : Fin k → Type} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]

theorem left_site (U : Op Y) : attachL Z B W (leftOp Y A U) =
    rightOp (Space A B W) _ (leftOp Y Z U) := by
  rw [attachL,StarAlgHom.comp_apply,StarAlgHom.comp_apply,left_eq,extend_pair,placeL_pair,map_one]
  ext ⟨c,i⟩ ⟨b,j⟩;rw [right_eq (Space A B W),relabel_entry,prodComm_apply,prodComm_apply];exact mul_comm _ _

theorem right_site (V : Op Z) : attachR Y A W (leftOp Z B V) =
    rightOp (Space A B W) _ (rightOp Y Z V) := by
  rw [attachR,StarAlgHom.comp_apply,StarAlgHom.comp_apply,left_eq,extend_pair,placeR_pair,map_one]
  ext ⟨c,i⟩ ⟨b,j⟩;rw [right_eq (Space A B W),relabel_entry,prodComm_apply,prodComm_apply];exact mul_comm _ _

structure Group (Y Z A B : Type) (W : Fin k → Type) where
  L : Op (Y × A)
  R : Op (Z × B)
  core : Terms (Space A B W)

namespace Group

variable (G : Group Y Z A B W)

def value := piece G.L G.R (mat G.core)
def U (soft : Bool) (P : Pair Y Z) := G.L - leftOp _ _ (P.first soft G.value)
def V (P : Pair Y Z) := G.R - leftOp _ _ P.R

theorem charge (soft : Bool) (P : Pair Y Z) :
    P.gain soft G.value = piece (G.U soft P) (G.V P) (mat G.core) := by
  simp only [Pair.gain,Pair.deleted,combine,U,V,value,piece,map_add,map_sub,left_site,right_site]
  abel

structure Cost (G : Group Y Z A B W) (b : ℝ) : Prop where
  local_core : Step.Local G.core
  first : ‖G.L‖ ≤ b
  last : ‖G.R‖ ≤ b
  links : mass G.core ≤ b

variable [Nonempty A] [Nonempty B] [∀ i,Nonempty (W i)]
    {G} {b a c : ℝ} {P : Pair Y Z}

theorem Cost.norm (h : G.Cost b) : ‖G.value‖ ≤ 3*b :=
  (piece_norm h.local_core _ _).trans (by linarith [h.first,h.last,h.links])

def Controlled (soft : Bool) (P : Pair Y Z) (K : Op (Space A B W × Y × Z)) (c : ℝ) :=
  ‖P.first soft K‖ ≤ c ∧ ‖P.R‖ ≤ c

omit [Nonempty A] [Nonempty B] [∀ (i : Fin k), Nonempty (W i)] in
theorem Cost.ends (h : G.Cost b) {soft : Bool} (hc : Controlled soft P G.value c) :
    ‖G.U soft P‖ ≤ b+c ∧ ‖G.V P‖ ≤ b+c := by
  exact ⟨(norm_sub_le _ _).trans (add_le_add h.first ((embed_norm _ _).trans hc.1)),
    (norm_sub_le _ _).trans (add_le_add h.last ((embed_norm _ _).trans hc.2))⟩

variable [Nonempty Y] [Nonempty Z]

theorem controlled (soft : Bool) (h : G.Cost b) (hp : P.herm) (hs : P.small a)
    (hk : G.value.IsHermitian) (hc : log (Fintype.card (Space A B W × Y × Z))+3*b+3*a ≤ c) :
    Controlled soft P G.value c := by
  have hh := Pair.price_bound soft hp hs hk
  have ht : ‖P.first soft G.value‖ ≤ ‖P.L‖+|P.price soft G.value| := by
    rw [Pair.first]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact ⟨by linarith [h.norm,hs.1],by linarith [h.norm,hs.1,hs.2,abs_nonneg (P.price soft G.value),norm_nonneg P.L]⟩

omit [Nonempty A] [Nonempty B] [∀ (i : Fin k), Nonempty (W i)] [Nonempty Y] [Nonempty Z] in
theorem weak : Controlled false (Pair.zero Y Z) G.value 0 := by
  simp [Controlled,Pair.first,Pair.price,Pair.zero]

end Group


end JointAreaLaws.Field
