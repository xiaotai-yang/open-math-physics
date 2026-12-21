import JointAreaLaws.Plane.ChainLayout
import JointAreaLaws.Functional

/-! Separating the classical input from the nearest-neighbor lead.
The incoming sign is the only dependence on the input bit. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Plane Real Equiv Finset CkgGap
open scoped Matrix.Norms.L2Operator Kronecker

theorem factor_norm {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty Y]
    (e : Z ≃ X × Y) (M : Op X) : ‖onFactor e M‖ = ‖M‖ := by
  have h := sx_relabel 0 (matKron M (1:Op Y)) e
  rw [sx_zero,sx_zero,left_isometry] at h
  exact h

abbrev Tail (l : ℕ) := Mid l × Bool
variable {l : ℕ}

def attach (q : Bool) (x : Tail l) : Lead l := ((q,x.1),x.2)

def tipX (l : ℕ) := mono (fun x : Tail l => (turn 0 x.1,x.2)) (fun _ => 1)

theorem tipX_h (l : ℕ) : (tipX l).IsHermitian :=
  mono_star (fun x => Prod.ext (turn_turn _ _) rfl) (fun _ => by simp)

theorem tipX_norm (l : ℕ) : ‖tipX l‖ = 1 := by
  have hs : tipX l * tipX l = 1 :=
    mono_sq (fun x => Prod.ext (turn_turn _ _) rfl) (fun _ => one_mul _)
  apply opNorm_unitary
  constructor <;> rw [star_eq_conjTranspose,(tipX_h _).eq,hs]

def rest (t : ℝ) (i : Fin l) : Op (Tail l) :=
  (pairTerm (profile (l+1) t) i.succ).submatrix (attach false) (attach false)

theorem rest_h (t : ℝ) (i : Fin l) : (rest t i).IsHermitian := by
  rw [IsHermitian,rest,conjTranspose_submatrix,pairTerm,Majorana.star_piece]

theorem tail_entry (t : ℝ) (i : Fin l) (q q' : Bool) (x y : Tail l) :
    pairTerm (profile (l+1) t) i.succ (attach q x) (attach q' y) =
      if q = q' then rest t i x y else 0 := by
  simp only [rest,submatrix_apply,pairTerm,Majorana.piece,show (cliff l).op = major l from rfl,
    lead_pair,Matrix.smul_apply,smul_eq_mul,mono_entry,bond_change,bondMark]
  simp only [
    show i.succ.castSucc = i.castSucc.succ from rfl,slots_mid,attach,Prod.mk.injEq]
  split_ifs <;> first | rfl | simp_all

theorem rest_bound {t : ℝ} (ht : 1 ≤ t) (i : Fin l) : ‖rest t i‖ ≤ t/2 := by
  let e := (prodAssoc Bool (Mid l) Bool).trans (prodComm _ _)
  have he : onFactor e (rest t i) = pairTerm (profile (l+1) t) i.succ := by
    ext ⟨⟨q,x⟩,b⟩ ⟨⟨q',y⟩,c⟩
    rw [onFactor_apply,submatrix_apply,kroneckerMap_apply,one_apply]
    change rest t i (x,b) (y,c) * (if q = q' then 1 else 0) =
      pairTerm _ i.succ (attach q (x,b)) (attach q' (y,c))
    rw [mul_ite,mul_one,mul_zero,tail_entry]
  rw [← factor_norm e,he]
  exact pair_bound ht _

def offset (l : ℕ) := (-(1:ℂ)/2) • tipX l

theorem offset_h (l : ℕ) : (offset l).IsHermitian :=
  (tipX_h l).smul (by simp [IsSelfAdjoint])

theorem offset_norm (l : ℕ) : ‖offset l‖ = 1/2 := by
  rw [offset,norm_smul,tipX_norm];norm_num

theorem input_entry (hl : 0 < l) (t : ℝ) (q q' : Bool) (x y : Tail l) :
    pairTerm (profile (l+1) t) (0:Fin (l+1)) (attach q x) (attach q' y) =
    if q = q' then (offset l + if q then tipX l else 0) x y else 0 := by
  have he : (0:Fin (l+1)) ≠ Fin.last l := by simp [Fin.ext_iff,hl.ne]
  have hm : forward (profile (l+1) t) (0:Fin (l+1)).castSucc (0:Fin (l+1)).succ = 1 := by
    simp [forward,profile]
  rw [pairTerm,Majorana.piece,hm,mul_one,show (cliff l).op = major l from rfl,atStart,
    Matrix.smul_apply,smul_eq_mul,mono_entry,bondMark,show (0:Fin (l+1)).castSucc = 0 from rfl,
    slots_head,ending,if_neg he]
  simp only [attach,bondChange,Fin.val_zero,if_true,Prod.mk.injEq]
  have hxy : ((turn 0 x.1,x.2) : Tail l) = y ↔ turn 0 x.1 = y.1 ∧ x.2 = y.2 :=
    Prod.ext_iff
  cases q <;> cases q' <;>
    simp [offset,tipX,mono_entry,bitSign,hxy] <;>
    split_ifs <;> simp [div_mul_eq_mul_div,Complex.I_mul_I]; ring

def baseRow (l : ℕ) (t : ℝ) := offset l + ∑ i : Fin l,rest t i

theorem baseRow_h (l : ℕ) (t : ℝ) : (baseRow l t).IsHermitian := by
  apply (offset_h _).add
  rw [IsHermitian,conjTranspose_sum];exact sum_congr rfl fun _ _ => (rest_h _ _).eq

theorem output_entry (hl : 0 < l) (t : ℝ) (q q' : Bool) (x y : Tail l) :
    (lead l t).mat (attach q x) (attach q' y) =
      if q = q' then (baseRow l t + if q then tipX l else 0) x y else 0 := by
  rw [lead,pair_sum,Fin.sum_univ_succ,Matrix.add_apply,input_entry hl]
  simp only [Matrix.sum_apply,tail_entry,baseRow,Matrix.add_apply]
  by_cases h : q = q' <;> simp [h,add_right_comm]

end JointAreaLaws.Device
