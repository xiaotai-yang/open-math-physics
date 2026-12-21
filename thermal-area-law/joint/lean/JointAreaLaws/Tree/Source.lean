import JointAreaLaws.Tree.Column

/-! The root observable compares to the ideal input bits after removing
repeats. On a placement representing a prescribed string, only particles
lying outside storage can be missed. -/
noncomputable section
namespace JointAreaLaws.Tree
open Matrix Gibbs Real Finset Core Equiv
set_option synthInstance.maxSize 512
variable {R C E : Type} {m n : ℕ} [DecidableEq C] [Fintype C]
  (D : Alphabet (Key m) C) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (O : Address R m → Test E)

def desired (O : Address R m → Test E) (q : Address R m → Bool) (r : R) (u : E) :=
  ∑ i : Key m,if q (r,i) then (O (r,i)).value u else 0

def occupants (x : Data R C m n) (r : R) (u : E) :=
  ∑ i,(select D O r (root m) (bank x r i)).value u

omit [Fintype C] in
theorem sum_slot (x : Data R C m n) (r : R) (u : E) :
    occupants D O x r u =
    ∑ i : Key m, (Core.count (bank x r) (D.code i):ℝ) * (O (r,i)).value u := by
  have h (c : C) : (select D O r (root m) c).value u =
      ∑ i,if c = D.code i then (O (r,i)).value u else 0 := by
    by_cases hv : D.valid c
    · obtain ⟨j,rfl⟩ := hv
      rw [select_code,if_pos (belongs_root _),sum_eq_single j,if_pos rfl]
      · intro i _ hn;exact if_neg (fun h => hn (D.code.injective h).symm)
      simp
    rw [select_bad D O hv]
    exact (sum_eq_zero fun i _ => if_neg (fun h => hv ⟨i,h.symm⟩)).symm
  unfold occupants
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

theorem counted (x : Data R C m n) (r : R) (u : E) :
    |occupants D O x r u - desired O (read D x) r u| ≤ (D.junk (bank x r):ℝ) * ‖u‖^2 := by
  rw [sum_slot,desired,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (i : Key m) :
      |(Core.count (bank x r) (D.code i):ℝ)*(O (r,i)).value u -
        (if read D x (r,i) then (O (r,i)).value u else 0)| ≤
      (D.excess (bank x r) (D.code i):ℝ)*‖u‖^2 := by
    rw [Alphabet.excess,if_neg (D.ne _),if_pos (D.valid_code _)]
    simp only [read,Alphabet.occupied,decide_eq_true_eq]
    split
    · rename_i h
      have hn : (1:ℝ) ≤ Core.count (bank x r) (D.code i) := by exact_mod_cast h
      rw [Nat.cast_sub h,Nat.cast_one,← sub_one_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hn)]
      exact mul_le_mul_of_nonneg_left ((O _).bound _) (sub_nonneg.mpr hn)
    · rename_i h; simp [Nat.eq_zero_of_not_pos h]
  apply (sum_le_sum fun i _ => he i).trans
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [Alphabet.junk,Nat.cast_sum]
  exact Lower.Tape.sum_embed D.code (fun i => Nat.cast_nonneg (α := ℝ)
    (D.excess (bank x r) i)) (fun _ _ => mem_univ _) D.code.injective.injOn
      (f := fun i => (D.excess (bank x r) (D.code i):ℝ)) (fun _ _ => le_rfl)

def away (x : Data R C m n) (r : R) :=
  (if x (r,port m n) = D.blank then (0:ℝ) else 1) +
  ∑ v : Node m, if x (r,external v) = D.blank then (0:ℝ) else 1

omit [Fintype C] in
theorem placement_read {x : Data R C m n} {q} (h : sound D x q) (r : R) (u : E) :
    |desired O q r u - occupants D O x r u| ≤ away D x r * ‖u‖^2 := by
  let f (v : Vertex m n) := (select D O r (root m) (x (r,v))).value u
  have he : ∑ v,f v = desired O q r u := by
    let y := fun v : Vertex m n => x (r,v)
    have hg (c : C) : (select D O r (root m) c).value u =
        ∑ i,if c = D.code i then (O (r,i)).value u else 0 := by
      by_cases hv : D.valid c
      · obtain ⟨j,rfl⟩ := hv
        rw [select_code,if_pos (belongs_root _),sum_eq_single j,if_pos rfl]
        · intro i _ hn; exact if_neg (fun hh => hn (D.code.injective hh).symm)
        simp
      rw [select_bad D O hv]
      exact (sum_eq_zero fun i _ => if_neg (fun h => hv ⟨i,h.symm⟩)).symm
    unfold f desired
    simp_rw [hg]
    rw [sum_comm,← h.2.2]
    apply sum_congr rfl;intro i _
    simp only [content,decide_eq_true_eq]
    by_cases hv : ∃ v,x (r,v) = D.code i
    · rw [if_pos hv]
      obtain ⟨v,hv⟩ := hv
      rw [sum_eq_single v,if_pos hv]
      · intro j _ hj
        exact if_neg fun h' => hj (congrArg Prod.snd
          (h.2.1 (r,j) (r,v) rfl (h'.trans hv.symm) (by rw [h'];exact D.ne _)))
      simp
    simp [not_exists.mp hv]
  have hv (z : Vertex m n) :
      |f z| ≤ (if x (r,z) = D.blank then (0:ℝ) else 1) * ‖u‖^2 := by
    unfold f;split
    · rename_i he';rw [he',select_bad D O D.invalid_blank];simp [silent]
    rw [one_mul];exact Test.bound _ _
  rw [← he,sum_vertices,show ∑ i, f (storage i) = occupants D O x r u from rfl,
    add_sub_cancel_left,away,add_mul,sum_mul]
  exact (abs_add_le _ _).trans (add_le_add (hv _) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => hv _)))

end JointAreaLaws.Tree
