import JointAreaLaws.Device.Output
import JointAreaLaws.Device.Assembly

/-! A common bank of classical-input paths realizes the ideal fields. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Plane Real Equiv Finset CkgGap Tree
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {I : Type} [Fintype I] [DecidableEq I] {l : ℕ}

def channel (i : I) (l : ℕ) :=
  onFactor ((Decode.together I (Mid l) Bool).trans (funSplitAt i (Tail l)))

def tailAt (x : Decode.Leads I l) (i : I) : Tail l := (x.1 i,x.2 i)

theorem channel_entry (i : I) (M : Op (Tail l)) (x y : Decode.Leads I l) :
    channel i l M x y =
      if ∀ j,j ≠ i → tailAt x j = tailAt y j then M (tailAt x i) (tailAt y i) else 0 := by
  have he := Decode.factor_entry i M (tailAt x) (tailAt y)
  rw [Decode.factor_ident] at he
  exact he

theorem ch_row (hl : 0 < l) (t : ℝ) (i : I)
    (p q : Decode.Data I) (x y : Decode.Leads I l) :
    Lower.oneFactor i (lead l t).mat (Decode.unpack I l (p,x)) (Decode.unpack I l (q,y)) =
    if p = q then (channel i l (baseRow l t) + if p i then channel i l (tipX l) else 0) x y
    else 0 := by
  have h (j) : Decode.unpack I l (p,x) j = Decode.unpack I l (q,y) j ↔
      p j = q j ∧ tailAt x j = tailAt y j := by
    change attach (p j) (tailAt x j) = attach (q j) (tailAt y j) ↔ _
    simp [attach,tailAt,and_assoc]
  rw [Decode.factor_entry]
  change (if ∀ j,j ≠ i → _ then (lead l t).mat (attach (p i) (tailAt x i))
    (attach (q i) (tailAt y i)) else 0) = _
  simp only [h,output_entry hl,Matrix.add_apply,channel_entry]
  by_cases hp : p = q
  · subst q
    cases p i <;> simp [channel_entry]
    split_ifs <;> simp
  rw [if_neg hp]
  split_ifs with hA hB <;> first | rfl | exact False.elim (hp (funext fun j => if hj : j = i then by rw [hj,hB] else (hA j hj).1))

variable {R : Type} [Fintype R] [DecidableEq R] {m : ℕ}
abbrev Bank (R : Type) (m l : ℕ) := Decode.Leads (Address R m) l

def bank (R : Type) [Fintype R] [DecidableEq R] (m l : ℕ) (t : ℝ) :
    Fields R (Bank R m l) m where
  base := ∑ a, channel a l (baseRow l t)
  field a := channel a l (tipX l)
  herm := by
    rw [IsHermitian,conjTranspose_sum]
    exact sum_congr rfl fun a _ => (embed_hermitian _ (baseRow_h _ _)).eq
  adj _ := embed_hermitian _ (tipX_h _)
  bound _ := (embed_norm _ _).trans_eq (tipX_norm _)

theorem ideal_eq (R : Type) [Fintype R] [DecidableEq R] (m : ℕ) (hl : 0 < l) (t : ℝ) :
    (Decode.ideal (Address R m) l t).mat = Decode.block (bank R m l t).aim := by
  rw [Decode.ideal,Energy.relabel_mat,Lower.tensorHeat_mat]
  ext ⟨p,x⟩ ⟨q,y⟩
  rw [Decode.block_entry,submatrix_apply,Matrix.sum_apply,Fields.aim,bank,← sum_add_distrib]
  simp only [ch_row hl,Matrix.sum_apply]
  split <;> simp [*]

end JointAreaLaws.Device
