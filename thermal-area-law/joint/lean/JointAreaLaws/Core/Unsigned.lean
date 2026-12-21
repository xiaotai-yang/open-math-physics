import JointAreaLaws.Core.Tags

/-! Heat-kernel domination for ordinary nearest-neighbor register
swaps, obtained by restricting the tagged system to an invariant span. -/
noncomputable section
namespace JointAreaLaws.Core
open Matrix Gibbs Real Equiv Finset Lower
open scoped Matrix.Norms.L2Operator

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

theorem comm_tag {P : Op (I → C × I)} (h : Generated univ P) :
    Commute (tag * (tag (I := I) (C := C))ᴴ) P := by
  apply h
  intro i _ j _
  change _ * _ = _ * _
  have hh := congrArg Matrix.conjTranspose (tag_bond (C := C) i j)
  rw [conjTranspose_mul,conjTranspose_mul,bond_star,unsigned_star] at hh
  rw [Matrix.mul_assoc,hh,← Matrix.mul_assoc,← Matrix.mul_assoc,tag_bond]

def pull (P : Op (I → C × I)) := (tag (I := I) (C := C))ᴴ * P * tag

theorem pull_herm {P : Op (I → C × I)} (hp : P.IsHermitian) : (pull P).IsHermitian := by
  rw [IsHermitian,pull,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hp.eq,Matrix.mul_assoc]

theorem pull_action {P : Op (I → C × I)} (h : Generated univ P) :
    P*tag = tag * pull P := by
  rw [pull,← Matrix.mul_assoc,← Matrix.mul_assoc,(comm_tag h).eq,Matrix.mul_assoc,
    Matrix.mul_assoc,tag_iso,Matrix.mul_one]

theorem pull_smooth {P : Op (I → C × I)} {t : ℝ} (hp : P.IsHermitian)
    (hg : Generated univ P) (hs : Smooth univ t P) : Smooth univ t (pull P) := by
  intro v x
  let y := zip x id
  have h := hs (tag *ᵥ v) y
  have he := intertwine_heat hp (pull_herm hp) _ (pull_action hg)
  rw [mulVec_mulVec,he,← mulVec_mulVec,tag_apply,norm_mul] at h
  have hv : Prod.snd ∘ y = id := rfl
  have ho : orbit univ (tag *ᵥ v) y = (size I)⁻¹ * orbit univ v x := by
    rw [orbit,orbit,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [tag_apply,norm_mul,show Prod.snd ∘ (y ∘ p) = ⇑p from rfl,parity_norm];rfl
  rw [ho,hv,show ‖parity (id : I → I)‖ = _ from parity_norm (1:Perm I),
    mul_left_comm _ (size I)⁻¹] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr (size_pos I))

theorem pull_bond (i j : I) : pull (bond (C × I) i j) = unsigned C i j := by
  rw [pull,Matrix.mul_assoc,tag_bond,← Matrix.mul_assoc,tag_iso,Matrix.one_mul]

variable {n : ℕ}
def path (n : ℕ) (C : Type) [DecidableEq C] := ∑ e : Fin n, unsigned C e.castSucc e.succ

theorem path_pull :
    pull (pathEnergy (n+1) (C × Fin (n+1)) 0 (n+1)) = path n C := by
  rw [pathEnergy,zero_add,Nat.Ico_zero_eq_range,sum_range_succ,
    nextBond,dif_neg (lt_irrefl _),add_zero,← Fin.sum_univ_eq_sum_range]
  rw [pull,Matrix.mul_sum,Matrix.sum_mul,path]
  exact sum_congr rfl fun e _ => by
    rw [nextBond,dif_pos (show e.val+1 < n+1 by omega)]
    exact pull_bond (C := C) e.castSucc e.succ

theorem unsigned_heat [Nonempty C] {m : ℕ} (hm : n+1 = 2^m) {t : ℝ} (ht : 0 < t) :
    ∃ K : Op (Register (n+1) C), K.IsHermitian ∧ Smooth univ t K ∧
      ∀ v, form K v ≤ 8*t*((n+1:ℕ):ℝ)^2 * form (path n C) v := by
  obtain ⟨P,hp,hg,hs,he⟩ := hierarchy (C := C × Fin (n+1)) m 0 (N := n+1) (by omega) t ht
  rw [← hm,show segment (N := n+1) 0 (n+1) = univ by ext;simp [mem_segment];omega] at hg hs
  refine ⟨pull P,pull_herm hp,pull_smooth hp hg hs,fun v => ?_⟩
  rw [← hm] at he
  rw [← path_pull,pull,pull,form_pull,form_pull]
  exact he _

theorem unsigned_form (i j : I) (v : (I → C) → ℂ) :
    2*form (unsigned C i j) v = ∑ x, ‖v x - v (x ∘ swap i j)‖^2 := by
  have he : (unsigned C i j)ᴴ * unsigned C i j = unsigned C i j + unsigned C i j := by
    rw [unsigned_star,unsigned,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      onSlots_mul,swap_mul_self,onSlots_one]
    abel
  rw [two_mul,← form_add,← he,form_gram,mass,unsigned,sub_mulVec,one_mulVec]
  simp only [Pi.sub_apply,onSlots_apply]

end JointAreaLaws.Core
