import ThermalSeparability.Signals.Reference
import ThermalSeparability.Recovery.Center

/-! A pair of spatially supported columns is exactly a pair of
emitting memories, after a change of coordinates. -/
noncomputable section
namespace ThermalSeparability.Columns
open Matrix hiding col
open Gibbs JointAreaLaws CkgGap Real Finset Analysis Locality
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  [DecidableEq I] [DecidableEq J] [DecidableEq X] [DecidableEq Y]
  {ρ : State X} {F G : I → Op X} {U : Op X}

variable {L L' : I → Op X} {R R' : J → Op X}

open Recovery
variable {A B E D : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq D]


def LeftLocal (e : (A × E) × (B × D) ≃ X) (L : I → Op X) :=
  ∀ i, ∃ M : Op A, renameOp e (L i) = fstOp _ (B × D) (fstOp A E M)

def RightLocal (e : (A × E) × (B × D) ≃ X) (R : J → Op X) :=
  ∀ j, ∃ M : Op B, renameOp e (R j) = sndOp (A × E) _ (fstOp B D M)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem pass_product (L : I → Op A) (R : J → Op B) (E D : Type)
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] :
    (pass E (col L) ⊗ₖ pass D (col R)).submatrix (weave I (A × E) J (B × D)) id =
      col (fun p : I × J => fstOp A E (L p.1) ⊗ₖ fstOp B D (R p.2)) := rfl

theorem fst_inj [Nonempty E] : Function.Injective (fstOp A E) := by
  intro X Y h
  ext i j : 1
  let a := Classical.arbitrary E
  have e := congrArg (fun M => M (i,a) (j,a)) h
  simpa [fst_eq,kroneckerMap_apply] using e

theorem snd_inj [Nonempty E] : Function.Injective (sndOp E A) := by
  intro X Y h
  ext i j : 1
  let a := Classical.arbitrary E
  have e := congrArg (fun M => M (a,i) (a,j)) h
  simpa [snd_eq,kroneckerMap_apply] using e

omit [DecidableEq I] in
theorem local_iso (e : Y ≃ X) (j : Op A →⋆ₐ[ℂ] Op Y) (hj : Function.Injective j)
    (h : Iso L) {M : I → Op A} (he : ∀ i, renameOp e (L i) = j (M i)) : Iso M := by
  apply Iso.of_sum
  apply hj
  rw [map_one,map_sum]
  simp only [map_mul,embed_star,←he]
  simp only [←embed_star,←map_mul,←map_sum,h.sum,map_one]

omit [DecidableEq I] in
theorem map_iso (e : Y ≃ X) (h : Iso L) : Iso (fun i => renameOp e (L i)) := by
  apply Iso.of_sum
  simp only [←embed_star,←map_mul,←map_sum,h.sum,map_one]

theorem via_pack (ρ : State X) (e : Y ≃ X) (h : Iso L) :
    (via (ρ.relabel e) (map_iso e h)).mat =
      (via ρ h).mat.submatrix ((Equiv.refl I).prodCongr e) ((Equiv.refl I).prodCongr e) := by
  let k := (Equiv.refl I).prodCongr e
  have he : col (fun i => renameOp e (L i)) = (col L).submatrix k e := rfl
  rw [via_mat,via_mat,he,State.relabel_mat,conjTranspose_submatrix,submatrix_mul_equiv,
    submatrix_mul_equiv]

theorem label_via (ρ : State X) (h : Iso L) :
    (left (via ρ h)).mat = (labelState ρ h).mat := by
  rw [left_mat,via_mat,label_mat]
  ext i j : 1
  rw [record,gram,packet_cross]
  simp only [matPtrace2,Matrix.mul_apply,conjTranspose_apply,col,of_apply,Matrix.trace,diag_apply]

theorem memory_via (ρ : State X) (h : Iso L) :
    (right (via ρ h)).mat = memory ρ L := by
  rw [right_mat,via_mat,memory_eq,amp,gram,conjTranspose_mul,root_star,←Matrix.mul_assoc,
    Matrix.mul_assoc (col L) (ρ.eval sqrt) (ρ.eval sqrt),root_sq]

theorem label_local (ρ : State X) (e : Y ≃ X) (h : Iso L) :
    (left (via (ρ.relabel e) (map_iso e h))).mat = (labelState ρ h).mat := by
  rw [left_mat,via_pack,←label_via,left_mat]
  ext i j : 1
  exact e.sum_comp (fun x => (via ρ h).mat (i,x) (j,x))

theorem memory_local (ρ : State X) (e : Y ≃ X) (h : Iso L) :
    (right (via (ρ.relabel e) (map_iso e h))).mat = (memory ρ L).submatrix e e := by
  rw [right_mat,via_pack,←memory_via ρ h,right_mat];rfl

theorem execute (σ : State ((A × E) × (B × D))) {l : I → Op A} {r : J → Op B}
    (_hl : Iso l) (_hr : Iso r)
    (P : Emitters A B I J) (pl : P.L = col l) (pr : P.R = col r)
    {F : I × J → Op ((A × E) × (B × D))} (hf : Iso F)
    (he : ∀ i, F i = fstOp A E (l i.1) ⊗ₖ fstOp B D (r i.2)) :
    (regroup ((P.withCenter E D).apply σ)).mat = (via σ hf).mat := by
  have e : ((P.withCenter E D).L ⊗ₖ (P.withCenter E D).R).submatrix
      (weave I (A × E) J (B × D)) id = col F := by
    change (pass E P.L ⊗ₖ pass D P.R).submatrix _ _ = _
    rw [pl,pr,pass_product,funext he]
  rw [regroup,State.relabel_mat,Emitters.apply,via_mat,via_mat]
  rw [←e,conjTranspose_submatrix]
  rw [←submatrix_mul_equiv _ _ _ (Equiv.refl ((A × E) × (B × D))),
    ←submatrix_mul_equiv _ _ _ (Equiv.refl ((A × E) × (B × D)))]
  rfl

end ThermalSeparability.Columns
