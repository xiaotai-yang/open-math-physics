import JointAreaLaws.Decode.Measurement

/-! The loss from extra systems in the conditioning region is at most
twice their joint entropy. No assumption on their dimension is needed. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset Equiv CkgGap Plane

def between (X Y Z F : Type) : ((X × Y × F) × Z) ≃ (((X × Y) × Z) × F) where
  toFun p := (((p.1.1,p.1.2.1),p.2),p.1.2.2)
  invFun p := ((p.1.1.1,p.1.1.2,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def moveOut (X Y Z F : Type) : (X × Y × Z) × F ≃ (((X × Y) × Z) × F) :=
  Equiv.prodCongr (Equiv.prodAssoc X Y Z).symm (Equiv.refl F)

variable {X Y Z F : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype F]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq F]
  (ρ : State (((X × Y) × Z) × F))

def buffered := ρ.relabel (between X Y Z F)
def unbuffered := ρ.relabel (moveOut X Y Z F)
def init := (left (buffered ρ)).relabel (Equiv.prodAssoc X Y F)
def finalPart := right (orient (unbuffered ρ))

theorem unbuffered_left : (left (unbuffered ρ)).mat = (orient (left ρ)).mat := by
  simp only [unbuffered,left_mat,orient,State.relabel_mat];rfl

theorem extra_first : (left (init ρ)).mat = (left (left ρ)).mat := by
  simp only [init,buffered,left_mat,State.relabel_mat]
  ext x y
  rw [matPtrace2,matPtrace2]
  simp only [submatrix_apply,matPtrace2]
  exact sum_comm

theorem extra_second : (right (init ρ)).mat = (right ρ).mat := by
  simp only [init,buffered,right_mat,left_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace1,matPtrace2,submatrix_apply,Fintype.sum_prod_type]
  rfl

theorem buffer_first : (left (right (left (buffered ρ)))).mat = (right (left (left ρ))).mat := by
  simp only [buffered,left_mat,right_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace1,matPtrace2,submatrix_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem buffer_second : (right (right (left (buffered ρ)))).mat = (right ρ).mat := by
  simp only [buffered,left_mat,right_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace1,matPtrace2,submatrix_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

theorem final_entropy : S (right (orient (buffered ρ))) = S (finalPart ρ) := by
  let e : (Y × F) × Z ≃ (Y × Z) × F :=
    ⟨fun p => ((p.1.1,p.2),p.1.2), fun q => ((q.1.1,q.2),q.1.2),fun _ => rfl,fun _ => rfl⟩
  have h : (right (orient (buffered ρ))).mat = ((finalPart ρ).relabel e).mat := by
    simp only [finalPart,buffered,unbuffered,right_mat,orient,State.relabel_mat]
    rfl
  rw [S_congr h,S_relabel]

theorem buffer_cost [Nonempty X] [Nonempty Y] [Nonempty Z] [Nonempty F] :
    conditional (left ρ) - 2*S (right ρ) ≤ conditional (buffered ρ) := by
  have ha := entropy_loss (init ρ)
  rw [S_congr (extra_first ρ),S_congr (extra_second ρ),init,S_relabel] at ha
  have hb := subadditivity (right (left (buffered ρ)))
  rw [S_congr (buffer_first ρ),S_congr (buffer_second ρ)] at hb
  have hc := ssa (unbuffered ρ)
  have hv : (right (left (unbuffered ρ))).mat = (right (orient (left ρ))).mat := by
    rw [right_mat,unbuffered_left,right_mat]
  rw [S_congr hv,S_congr (unbuffered_left ρ),
    show S (orient (left ρ)) = _ from S_relabel _ _,← finalPart,
    show S (unbuffered ρ) = S ρ from S_relabel _ _] at hc
  rw [conditional,conditional,final_entropy,show S (buffered ρ) = S ρ from S_relabel _ _]
  linarith

end JointAreaLaws.Decode
