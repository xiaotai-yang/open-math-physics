import JointAreaLaws.Packing.Borders

/-! An interaction is owned by the group containing its first occupied site. No crossing can leave the last group. The number of terms in a row is linear in the width. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input
variable {R k n m d : ℕ} {l : List ℕ}

def owner (R k n m : ℕ) (l : List ℕ) := row R k n m (l.headD 0)

namespace Shape
variable (h : Shape R k n m)

theorem side_placed (s : Fin n) : side k (level R k n m s.val) =
    (h.place s).1.val*3 + (h.place s).2.1.val := by
  rw [level,h.slab_of,side_of]

include h
theorem side_lt {s : ℕ} (hs : s < n) : side k (level R k n m s) < 3*m := by
  have ht := h.side_placed ⟨s,hs⟩
  simp only at ht
  omega

theorem level_used {j : Fin m} {w : Fin 3} {t : Fin (k+2)} {r : Fin R} {b : Fin 2}
    (hs : used n j (w,t,r,b)) : level R k n m (source n j (w,t,r,b)) = slab j w t := by
  have he := h.slab_of ⟨source n j (w,t,r,b),hs.2⟩
  rw [h.back hs] at he;exact he

end Shape

namespace Short
variable (hl : Short R n l) (h : Shape R k n m)
include hl

theorem head_lt : l.headD 0 < n := (hl.mid _ hl.head).2.trans_lt hl.lt

include h
theorem bucket_lt : bucket R k n m l + 1 < 6*m := by
  have h₁ := h.side_lt hl.head_lt
  have h₂ := h.side_lt hl.lt
  unfold bucket beginAt endAt;omega

theorem owner_eq : owner R k n m l = bucket R k n m l / 6 := by
  have ht := hl.first h
  have hs := h.side_placed ⟨l.headD 0,hl.head_lt⟩
  have he := h.row_of ⟨l.headD 0,hl.head_lt⟩
  unfold beginAt at ht
  simp only at hs he
  unfold owner;omega

theorem owner_lt : owner R k n m l < m := by
  rw [hl.owner_eq h];have ht := hl.bucket_lt h;omega

end Short

variable (S : Source d R)
def chunk (S : Source d R) (k m j : ℕ) := S.zs.filter fun Z =>
  decide (owner R k S.Λ.length m (sites Z) = j)

def bin (S : Source d R) (k m j : ℕ) :=
  S.zs.filter fun Z => decide (bucket R k S.Λ.length m (sites Z) = j)

@[simp] theorem in_chunk {j : ℕ} {Z : S.Λ.Region} : Z ∈ chunk S k m j ↔
    Z ∈ S.zs ∧ owner R k S.Λ.length m (sites Z) = j := by simp [chunk]

@[simp] theorem in_bin {j : ℕ} {Z : S.Λ.Region} : Z ∈ bin S k m j ↔
    Z ∈ S.zs ∧ bucket R k S.Λ.length m (sites Z) = j := by simp [bin]

theorem sub_bin (h : Shape R k S.Λ.length m) (j : ℕ) :
    bin S k m j = (chunk S k m (j / 6)).filter fun Z =>
      decide (bucket R k S.Λ.length m (sites Z) = j) := by
  unfold bin chunk;rw [List.filter_filter]
  apply List.filter_congr
  intro Z hz
  by_cases he : bucket R k S.Λ.length m (sites Z) = j <;> simp [he,(short S hz).owner_eq h]

theorem chunk_max (h : Shape R k S.Λ.length m) (j : ℕ) :
    (chunk S k m j).length ≤ 2 * span R k * many R := by
  let U := Finset.Ico (cut R k S.Λ.length m j) (cut R k S.Λ.length m (j+1))
  let x (i : ℕ) := S.Λ.site ⟨i%S.Λ.length,Nat.mod_lt _ (Nat.succ_pos _)⟩
  let T (i : ℕ) := (S.Λ.ball (x i) R).powerset
  have he : (chunk S k m j).toFinset ⊆ U.biUnion T := by
    intro Z hz
    obtain ⟨hb,ho⟩ := (in_chunk S).mp (List.mem_toFinset.mp hz)
    have hs := short S hb
    obtain ⟨y,hy,ey⟩ := mem_sites.mp hs.head
    have hxy : x ((sites Z).headD 0) = y := by
      apply pos_injective
      change ((sites Z).headD 0)%S.Λ.length = pos y
      rw [Nat.mod_eq_of_lt hs.head_lt,ey]
    refine mem_biUnion.mpr ⟨_,mem_Ico.mpr ((h.row_iff hs.head_lt).mp ho),
      mem_powerset.mpr fun z hz => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [hxy];exact S.H.range Z ((S.present _).mp hb) _ hy _ hz
  rw [← List.toFinset_card_of_nodup (show (chunk S k m j).Nodup from S.once.filter _)]
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => many R) ?_).trans
  · rw [sum_const,smul_eq_mul,Nat.card_Ico];exact Nat.mul_le_mul_right _ (cut_diff ..)
  intro i _
  rw [show T i = (S.Λ.ball (x i) R).powerset from rfl,card_powerset]
  exact Nat.pow_le_pow_right (by omega) (by simpa [regionCap] using S.Λ.ball_card (x i) R)

theorem bin_max (h : Shape R k S.Λ.length m) (j : ℕ) :
    (bin S k m j).length ≤ 2 * span R k * many R := by
  rw [sub_bin S h];exact List.length_filter_le _ _ |>.trans (chunk_max S h _)


end JointAreaLaws.Packing
