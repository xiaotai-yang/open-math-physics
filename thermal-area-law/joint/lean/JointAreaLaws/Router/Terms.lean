import JointAreaLaws.Router.Leads
import JointAreaLaws.Router.Checks
import JointAreaLaws.Router.Edges

/-! Exact reconstruction of the virtual Hamiltonian, including the unconditioned offset at each lead input. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} [Fintype R] [DecidableEq R] {m n l : ℕ}

def ratio (m n : ℕ) := amount n / 2^m

def switch (n : ℕ) (a : Address R m) := asNumber (fun z : Raw R m n => bit (flag (z.2.1 (leafAt n a))))

def startAt (n : ℕ) (a : Address R m) : Cell R m n := (leafAt n a,0)

def signOp (n l : ℕ) (a : Address R m) := switch n a ⊗ₖ channel a l (tipX l)

def entrance (n l : ℕ) (a : Address R m) :=
  panel n a l (offset l) + (ratio m n:ℂ) • signOp n l a

def rails (n : ℕ) (t : ℝ) (a : Address R m) (i : Fin l) := panel n a l (rest t i)

theorem sign_eq (n l : ℕ) (a : Address R m) :
    signOp n l a =
    monitor l (fun x => bit (flag (x (leafAt n a)))) * panel n a l (tipX l) :=
  (cross _ _).symm

theorem sign_entry (n l : ℕ) (a : Address R m) (z w : Raw R m n) (x y : Bank R m l) :
    signOp n l a (z,x) (w,y) =
      if z = w then (if flag (z.2.1 (leafAt n a)) then channel a l (tipX l) else 0) x y else 0 := by
  rw [signOp,kroneckerMap_apply,switch,asNumber,diagonal_apply]
  by_cases h : z = w
  · subst w;cases hf : flag (z.2.1 (leafAt n a)) <;> simp [bit]
  simp [h]

theorem entrance_acts (P : Floor R m n l) (a : Address R m) :
    Acts P.pack {P.cell (startAt n a),P.lead (a,0)} (entrance n l a) := by
  have he := (P.tip_here a).mono (B := ({P.cell (startAt n a),P.lead (a,0)} : P.grid.Region))
    (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
  rw [entrance,sign_eq]
  apply Acts.add
  · rw [offset,map_smul];exact he.smul _
  apply Acts.smul
  apply Acts.mul _ he
  apply monitor_acts
  intro x y hc
  rw [flag,flag,hc.data (leafAt n a) 0 (mem_insert_self _ _)]

theorem entrance_h (n l : ℕ) (a : Address R m) : (entrance n l a).IsHermitian := by
  apply IsHermitian.add (embed_hermitian _ (offset_h _))
  apply IsHermitian.smul _ (by simp [IsSelfAdjoint])
  refine kron_adj ?_ (embed_hermitian _ (tipX_h _))
  rw [switch,asNumber]
  ext x y
  by_cases h : x = y
  · subst y;simp [conjTranspose_apply]
  simp [conjTranspose_apply,h,Ne.symm h]

theorem ratio_pos (m n : ℕ) : 0 < ratio m n := div_pos (amount_pos _) (by positivity)
theorem ratio_bound (hn : 2^m ≤ n+1) : 1 ≤ ratio m n := by
  rw [ratio,le_div_iff₀ (by positivity),one_mul,amount];exact_mod_cast hn

theorem entrance_norm (hn : 2^m ≤ n+1) (l : ℕ) (a : Address R m) :
    ‖entrance n l a‖ ≤ 2*ratio m n := by
  rw [entrance,sign_eq]
  refine (norm_add_le _ _).trans ?_
  have hv := (embed_norm (panel n a l) (offset l)).trans_eq (offset_norm l)
  have hs := (embed_norm (panel n a l) (tipX l)).trans_eq (tipX_norm l)
  have he := monitor_norm l (fun x => bit (flag (x (leafAt n a)))) (u := 1)
    (fun _ => ⟨bit_nn _,bit_le _⟩)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (ratio_pos _ _).le]
  have hw := (norm_mul_le _ _).trans (mul_le_one₀ he (norm_nonneg _) hs)
  linarith [mul_le_of_le_one_right (ratio_pos m n).le hw,ratio_bound hn]

def wiring (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) (t : ℝ) :=
  (∑ a : Address R m,entrance n l a) + ∑ a : Address R m,∑ j : Fin l,rails n t a j

theorem wiring_eq (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) (t : ℝ) :
    wiring R m n l t =
      rightOp (Raw R m n) _ (Device.bank R m l t).base +
      (ratio m n:ℂ) • ∑ a,signOp n l a := by
  simp only [wiring,entrance,rails,Device.bank,baseRow,panel,StarAlgHom.comp_apply,
    map_sum,map_add,sum_add_distrib,Finset.smul_sum]
  abel

theorem memory_eq (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) (h t : ℝ) :
    Decode.block (fun z : Raw R m n => (Device.bank R m l t).localEnergy h z.2.1) =
      wiring R m n l t + monitor l (fun x => 24*h*(faults x + copies x)) +
        monitor l (fun x => 2*Device.congestion x) := by
  rw [wiring_eq,right_eq,monitor_entry,monitor_entry]
  ext ⟨z,x⟩ ⟨w,y⟩
  simp only [Decode.block_entry,Fields.localEnergy,Fields.fieldAt,Matrix.add_apply,Matrix.smul_apply,
    Matrix.sum_apply,kroneckerMap_apply,smul_eq_mul,one_apply,sign_entry,diagonal_apply,
    Prod.mk.injEq,soft,ratio,Complex.ofReal_add,Fields.gateTerm]
  by_cases hzw : z = w
  · subst w
    by_cases he : x = y <;> simp [he,Device.bank,add_assoc]
  simp [hzw]

variable {q : ℝ} (hq : |q| ≤ 1)

def main (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) (T h t : ℝ) (hq : |q| ≤ 1) :=
  (∑ a : Arc R m n,localEdge hq T l a) +
    (∑ v : Slot R m n,∑ i,rule h l v i) + wiring R m n l t

theorem full (R : Type) [Fintype R] [DecidableEq R] (m n l : ℕ) (T h t : ℝ) :
    ((Device.bank R m l t).virtual hq n h T).mat =
      main R m n l T h t hq + ∑ w : Weak R m,wireEdge hq T n l w := by
  rw [Fields.virtual_mat,Fields.matrix,memory_eq,main,rule_all]
  have he := edges_all hq T R m n l
  change (T:ℂ) • Floor.extend R m n l (combo hq R m n) + _ = _
  rw [← sub_eq_iff_eq_add'] at he
  rw [← he]
  abel


end JointAreaLaws.Router
