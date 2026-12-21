import JointAreaLaws.Packing.Switch

/-! Slab and cell matrices. Products follow the physical order before the spatial relabelling in the circuit. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower
variable {d R k m p : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

abbrev Reg (A : Type) (k : ℕ) := Space A A (fun _ : Fin k => A)
def series (V : Fin (k+2) → Op A) : Op (Reg A k) :=
  word (V 0) (V (Fin.last _)) (fun i => V i.castSucc.succ)

omit [DecidableEq A] [Fintype A] [Nonempty A] in
theorem series_eq (V : Fin (k+2) → Op A) :
    series V = (V 0 ⊗ₖ V (Fin.last _)) ⊗ₖ tensor (fun i : Fin k => V i.castSucc.succ) := rfl

omit [DecidableEq A] [Fintype A] [Nonempty A] in
theorem series_star (V : Fin (k+2) → Op A) : (series V)ᴴ = series fun i => (V i)ᴴ := by
  rw [series_eq,conjTranspose_kronecker,conjTranspose_kronecker,tensor_star];rfl

omit [Fintype A] [Nonempty A] in
theorem series_id (V : Fin (k+2) → Op A) (h : ∀ i,V i = 1) : series V = 1 := by
  unfold series;simp only [h];exact word_one

theorem series_small (V : Fin (k+2) → Op A) (h : ∀ i, ‖V i‖ ≤ 1) : ‖series V‖ ≤ 1 := by
  rw [series_eq];exact kron_small (kron_small (h _) (h _)) (tensor_small fun _ => h _)

theorem series_link (V : Fin (k+2) → Op A) (h : ∀ i, ‖V i‖ ≤ 1) (j : Fin (k+1))
    (he : ∀ i,V i ≠ 1 → i.val = j.val ∨ i.val = j.val+1) : Net.Link (series V) := by
  let Q : Net A A (fun _ : Fin k => A) Bool :=
    ⟨fun s => if s then V 0 else 1,fun s => if s then V (Fin.last _) else 1,
      fun i s t => if s || t then V i.castSucc.succ else 1⟩
  refine ⟨Q,j,?_,?_,?_,?_,?_⟩
  · intro s;cases s
    · exact opNorm_one.le
    exact h _
  · intro s;cases s
    · exact opNorm_one.le
    exact h _
  · intro i s t;dsimp only [Q];split
    · exact h _
    exact opNorm_one.le
  · exact word_one
  have hl : Q.left (Net.choiceAt j 0) = V 0 := by
    simp only [Q,Net.choiceAt,decide_eq_true_eq,Fin.ext_iff,Fin.val_zero]
    split
    · rfl
    by_contra hn;have ht := he 0 (Ne.symm hn);simp only [Fin.val_zero] at ht;omega
  have hr : Q.right (Net.choiceAt j (Fin.last k)) = V (Fin.last _) := by
    simp only [Q,Net.choiceAt,decide_eq_true_eq,Fin.ext_iff,Fin.val_last]
    split
    · rfl
    by_contra hn;have ht := he (Fin.last _) (Ne.symm hn);simp only [Fin.val_last] at ht;omega
  have hm (i : Fin k) :
      Q.mid i (Net.choiceAt j i.castSucc) (Net.choiceAt j i.succ) = V i.castSucc.succ := by
    simp only [Q,Net.choiceAt,Bool.or_eq_true,decide_eq_true_eq,Fin.ext_iff,Fin.val_succ,
      Fin.val_castSucc]
    split
    · rfl
    by_contra hn
    have ht := he _ (Ne.symm hn)
    simp only [Fin.val_succ,Fin.val_castSucc] at ht;omega
  unfold Net.term;rw [hl,hr];simp only [hm];rfl

variable (Λ : Box 1 d) (l : List ℕ) (u : Pairing d p) (j : Fin m) (w : Fin 3)

def plate (t : Fin (k+2)) : Op (Letter d R) :=
  tensor fun r => tensor fun b => switch Λ l u (j,w,t,r,b)

def sectionOp (R k : ℕ) := series (fun t : Fin (k+2) =>
  (plate Λ l u j w (flipAt w t) : Op (Letter d R)))

def panelOp (R k : ℕ) := sectionOp Λ l u j 1 R k ⊗ₖ
  (sectionOp Λ l u j 0 R k ⊗ₖ sectionOp Λ l u j 2 R k)

theorem plate_small (t : Fin (k+2)) : ‖(plate Λ l u j w t : Op (Letter d R))‖ ≤ 1 :=
  tensor_small fun _ => tensor_small fun _ => switch_small _ _ _ _

theorem section_small (R k : ℕ) : ‖sectionOp Λ l u j w R k‖ ≤ 1 :=
  series_small _ fun _ => plate_small _ _ _ _ _ _

theorem panel_small (R k : ℕ) : ‖panelOp Λ l u j R k‖ ≤ 1 :=
  kron_small (section_small ..) (kron_small (section_small ..) (section_small ..))

theorem plate_star (t : Fin (k+2)) :
    (plate Λ l u j w t : Op (Letter d R))ᴴ = plate Λ l u.swap j w t := by
  simp only [plate,tensor_star,switch_star]

theorem section_star (R k : ℕ) : (sectionOp Λ l u j w R k)ᴴ = sectionOp Λ l u.swap j w R k := by
  simp only [sectionOp,series_star,plate_star]

theorem plate_hit (t : Fin (k+2)) (h : (plate Λ l u j w t : Op (Letter d R)) ≠ 1) :
    ∃ r : Fin R, ∃ b : Fin 2, marked Λ.length l (j,w,t,r,b) := by
  by_contra! hn
  apply h
  simp only [plate,switch,if_neg (hn _ _),tensor_one]


end JointAreaLaws.Packing
