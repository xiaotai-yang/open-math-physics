import JointAreaLaws.Lower.Line
import JointAreaLaws.Distill.Serial

/-! Reflection takes each clock slot to a clock slot in the other half.
Consequently the qubit expansion has an exact midpoint cut. -/
noncomputable section
namespace JointAreaLaws.Lower.Tape
open Gibbs Finset Real
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536
variable {m n k : ℕ} [NeZero m]

def widths (m n : ℕ) [NeZero m] : Distill.Width (chain m n) where
  bits i := 1+3*Fintype.card (Slot ((coord m n).symm i))
  lo _ := by omega
  hi i := by have := slot_card ((coord m n).symm i);omega
  card i := by
    let z := (coord m n).symm i
    change Fintype.card (Cell z) - 1 + 1 = 2^(1+3*Fintype.card (Slot z))
    rw [Nat.sub_add_cancel (cell_pos z),Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,show Fintype.card Letter = 4 by decide,
      pow_add,pow_mul]
    norm_num

def reflectSite (m n : ℕ) : Equiv.Perm (Site m n) :=
  Fin.revPerm.prodCongr Fin.revPerm

omit [NeZero m] in
theorem reflect_eq (z : Site m n) : reflectSite m n z = (z.1.rev,z.2.rev) := rfl

omit [NeZero m] in
theorem reflect_place (e : Fin n) (i : Fin (2*m)) :
    place e.rev i.rev = reflectSite m n (place e i) := by
  unfold place
  have hv : i.rev.val = 2*m - (i.val + 1) := Fin.val_rev i
  split_ifs <;> rw [reflect_eq]
  all_goals first | omega | (apply Prod.ext <;> apply Fin.ext <;>
    simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ] <;> omega)

def reflectSlot (z : Site m n) : Slot z ≃ Slot (reflectSite m n z) where
  toFun p := ⟨(p.val.1.rev,p.val.2.rev),(reflect_place _ _).trans (congrArg _ p.property)⟩
  invFun p := ⟨(p.val.1.rev,p.val.2.rev),by
    rw [reflect_place,p.property]
    simp [reflect_eq]⟩
  left_inv p := Subtype.ext (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))
  right_inv p := Subtype.ext (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))

theorem mid (hk : n+1=2*k) : 2*(widths m n).start (k*m) = (widths m n).total := by
  let f := (widths m n).bits
  let r := (coord m n).symm.trans ((reflectSite m n).trans (coord m n))
  have hr (i) : f (r i)=f i := by
    obtain ⟨z,rfl⟩ := (coord m n).surjective i
    simp only [f,r,widths,Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [Fintype.card_congr (reflectSlot z)]
  have hm (i) : r i ∈ cut m n k ↔ i ∉ cut m n k := by
    obtain ⟨z,rfl⟩ := (coord m n).surjective i
    simp only [r,Equiv.trans_apply,Equiv.symm_apply_apply,cut_coord,reflect_eq,Fin.val_rev]
    omega
  have hs : (∑ i ∈ cut m n k,f i) = ∑ i ∈ (cut m n k)ᶜ,f i := by
    have he := Equiv.sum_comp r (fun i => if i ∈ cut m n k then f i else 0)
    simp only [hm,hr,← sum_filter] at he
    have ha : (univ.filter fun a => a ∈ cut m n k) = cut m n k := by ext; simp
    have hb : (univ.filter fun a => a ∉ cut m n k) = (cut m n k)ᶜ := by ext; simp
    exact (sum_congr ha.symm (fun _ _ => rfl)).trans (he.symm.trans (sum_congr hb (fun _ _ => rfl)))
  change 2 * (∑ i ∈ cut m n k,f i) = ∑ i,f i
  rw [two_mul,← sum_add_sum_compl (cut m n k) f,hs]

end JointAreaLaws.Lower.Tape
