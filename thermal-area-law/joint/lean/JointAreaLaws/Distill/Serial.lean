import JointAreaLaws.Distill.ArrayCut
import JointAreaLaws.Lower.Cut

/-! Replace a chain site by a contiguous block of one to seven qubits.
The block lengths may vary. Two interacting sites at distance at most
two give a qubit interaction of diameter at most twenty. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

structure Width {d : ℕ} (Λ : Box 1 d) where
  bits : Λ.Point → ℕ
  lo : ∀ i,0 < bits i
  hi : ∀ i,bits i ≤ 7
  card : ∀ i,Λ.spin i+1=2^bits i

namespace Width
variable {d : ℕ} {Λ : Box 1 d} (W : Width Λ)

def total := ∑ i,W.bits i
def start (k : ℕ) := ∑ i ∈ Λ.initial k,W.bits i
abbrev Bits (W : Width Λ) := Σ i : Λ.Point, Fin (W.bits i)

theorem total_pos : 0 < W.total :=
  sum_pos (fun i _ => W.lo i) univ_nonempty

theorem start_le (k) : W.start k ≤ W.total :=
  sum_le_sum_of_subset (subset_univ _)

theorem start_mono : Monotone W.start := by
  intro a b h
  exact sum_le_sum_of_subset (fun i hi =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩)

theorem position (i : Λ.Point) :
    W.start ((i 0).val+1) = W.start (i 0).val + W.bits i := by
  have h : Λ.initial ((i 0).val+1) = insert i (Λ.initial (i 0).val) := by
    ext j
    have hi : (j 0).val = (i 0).val ↔ j=i := by
      refine ⟨fun e => ?_,by rintro rfl; rfl⟩
      funext k;rw [Subsingleton.elim k 0]; exact Fin.ext e
    simp only [Box.initial,mem_filter,mem_univ,true_and,mem_insert,← hi]
    omega
  rw [start,h,sum_insert (by simp [Box.initial]),add_comm];rfl

theorem jump (k : ℕ) : W.start (k+1) ≤ W.start k + 7 := by
  by_cases h : ∃ i : Λ.Point,(i 0).val = k
  · obtain ⟨i,rfl⟩ := h
    rw [position];exact Nat.add_le_add_left (W.hi _) _
  have he : Λ.initial (k+1) = Λ.initial k := by
    ext j
    have hn : (j 0).val ≠ k := fun hh => h ⟨j,hh⟩
    simp only [Box.initial,mem_filter,mem_univ,true_and]
    omega
  unfold start;rw [he];omega

def index (p : W.Bits) : ℕ := W.start (p.1 0).val + p.2.val

theorem before (p : W.Bits) {k : ℕ} : W.index p < W.start k ↔ (p.1 0).val < k := by
  constructor
  · intro h; by_contra! h'
    exact h.not_ge ((W.start_mono h').trans (Nat.le_add_right _ _))
  intro h
  apply lt_of_lt_of_le _ (W.start_mono (show (p.1 0).val+1 ≤ k from h))
  rw [position];exact Nat.add_lt_add_left p.2.isLt _

theorem lt_total (p : W.Bits) : W.index p < W.total :=
  ((W.before p).mpr (lt_add_one _)).trans_le (W.start_le _)

theorem unique : Function.Injective W.index := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  have ha : i=j := by
    have hx : W.start (i 0).val ≤ W.index ⟨i,x⟩ := Nat.le_add_right _ _
    have hy : W.start (j 0).val ≤ W.index ⟨j,y⟩ := Nat.le_add_right _ _
    have hl : ¬ (i 0).val < (j 0).val := fun he =>
      ((W.before ⟨i,x⟩).mpr he).not_ge (h.symm ▸ hy)
    have hr : ¬ (j 0).val < (i 0).val := fun he =>
      ((W.before ⟨j,y⟩).mpr he).not_ge (h ▸ hx)
    funext t;rw [Subsingleton.elim t 0]; exact Fin.ext (by omega)
  subst j
  simp only [index,add_right_inj] at h
  rw [Fin.ext h]

def number : W.Bits ≃ Fin W.total :=
  Equiv.ofBijective (fun p => ⟨W.index p,W.lt_total p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => W.unique (congrArg Fin.val h), by
        rw [Fintype.card_fin,Fintype.card_sigma];simp [total]⟩)

theorem max_dist (x y : W.Bits) (h : Λ.distance x.1 y.1 ≤ 2) :
    Nat.dist (W.index x) (W.index y) ≤ 20 := by
  have le (p q : W.Bits) (he : (p.1 0).val ≤ (q.1 0).val+2) : W.index p ≤ W.index q+20 := by
    let k := (q.1 0).val
    have hp : W.index p < W.start (k+3) := (W.before _).mpr (Nat.lt_succ_of_le he)
    have hq : W.start k ≤ W.index q := Nat.le_add_right _ _
    have := W.jump k
    have h₁ : W.start (k+2) ≤ W.start (k+1)+7 := W.jump (k+1)
    have h₂ : W.start (k+3) ≤ W.start (k+2)+7 := W.jump (k+2)
    omega
  rw [Box.distance,Fin.sum_univ_one,Nat.dist] at h
  have h₁ := le x y (by omega)
  have h₂ := le y x (by omega)
  unfold Nat.dist;omega

end Width
end JointAreaLaws.Distill
