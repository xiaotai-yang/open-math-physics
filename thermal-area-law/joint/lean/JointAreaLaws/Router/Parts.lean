import JointAreaLaws.Router.Locality

/-! Grouping instruction terms and the congestion penalty by cell pair. -/
noncomputable section
namespace JointAreaLaws.Router
open Tree Clock Device Equiv Finset Plane Gibbs Matrix Cells
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {R : Type} {m n l : ℕ}
abbrev Code (m : ℕ) :=
  (Unit ⊕ Unit ⊕ Fin m ⊕ Bool ⊕ Pos m ⊕ Unit) ⊕
    (Clock.Branch ⊕ Clock.Branch × Pos m ⊕ Clock.Branch × Fin m ⊕ Unit)

def item : Code m → Item m
  | .inl (.inl _) => .inl .sync
  | .inl (.inr (.inl _)) => .inl .finish
  | .inl (.inr (.inr (.inl i))) => .inl (.pair i)
  | .inl (.inr (.inr (.inr (.inl b)))) => .inl (.block b)
  | .inl (.inr (.inr (.inr (.inr (.inl i))))) => .inl (.initial i)
  | .inl (.inr (.inr (.inr (.inr (.inr _))))) => .inl .reject
  | .inr (.inl b) => .inr (.begin b)
  | .inr (.inr (.inl (b,i))) => .inr (.fire b i)
  | .inr (.inr (.inr (.inl (b,i)))) => .inr (.next b i)
  | .inr (.inr (.inr (.inr _))) => .inr .finish

theorem item_card (m : ℕ) : (Fintype.card (Item m):ℝ) ≤ 20*(m+1:ℝ) := by
  have h : Function.Surjective (item (m := m)) := by
    rintro (p|g)
    · cases p with
      | sync => exact ⟨.inl (.inl ()),rfl⟩
      | finish => exact ⟨.inl (.inr (.inl ())),rfl⟩
      | pair i => exact ⟨.inl (.inr (.inr (.inl i))),rfl⟩
      | block b => exact ⟨.inl (.inr (.inr (.inr (.inl b)))),rfl⟩
      | initial i => exact ⟨.inl (.inr (.inr (.inr (.inr (.inl i))))),rfl⟩
      | reject => exact ⟨.inl (.inr (.inr (.inr (.inr (.inr ()))))),rfl⟩
    cases g with
    | begin b => exact ⟨.inr (.inl b),rfl⟩
    | fire b i => exact ⟨.inr (.inr (.inl (b,i))),rfl⟩
    | next b i => exact ⟨.inr (.inr (.inr (.inl (b,i)))),rfl⟩
    | finish => exact ⟨.inr (.inr (.inr (.inr ()))),rfl⟩
  have he := Fintype.card_le_of_surjective _ h
  simp [Code,Pos,show Fintype.card Clock.Branch = 3 by decide] at he
  exact_mod_cast (by rw [Fintype.card_sum];omega : Fintype.card (Item m) ≤ 20*(m+1))

variable [Fintype R] [DecidableEq R] {q : ℝ} (hq : |q| ≤ 1) (T : ℝ)

def monitor (l : ℕ) (f : Book R m n → ℝ) : Op (System R m n l) :=
  Floor.extend R m n l (asNumber fun z => f z.2.1)

theorem monitor_entry (l : ℕ) (f : Book R m n → ℝ) :
    monitor l f = diagonal (fun z => (f z.1.2.1:ℂ)) := left_diag _ _

theorem monitor_h (l : ℕ) (f : Book R m n → ℝ) : (monitor l f).IsHermitian := by
  rw [monitor_entry]
  ext i j
  by_cases h : i = j
  · subst j;simp [conjTranspose_apply]
  simp [conjTranspose_apply,h,Ne.symm h]

theorem monitor_norm (l : ℕ) (f : Book R m n → ℝ) {u : ℝ} (h : ∀ x,0 ≤ f x ∧ f x ≤ u) :
    ‖monitor l f‖ ≤ u := by
  rw [monitor_entry]
  rw [Matrix.l2_opNorm_diagonal]
  have hu := (h (fun _ => empty m)).1.trans (h (fun _ => empty m)).2
  apply (pi_norm_le_iff_of_nonneg hu).mpr
  intro x;rw [Complex.norm_real,Real.norm_of_nonneg (h _).1];exact (h _).2

theorem monitor_acts (P : Floor R m n l) (A : P.grid.Region) (f : Book R m n → ℝ)
    (h : ∀ x y : Raw R m n,Content (P.observes A) x y → f x.2.1 = f y.2.1) :
    Acts P.pack A (monitor l f) := by
  rw [monitor_entry];apply diag_acts
  exact fun x y he => congrArg Complex.ofReal (h _ _ ((P.agree A x y).mp he).1)

theorem monitor_sum {I : Type} [Fintype I] (l : ℕ) (f : I → Book R m n → ℝ) :
    (∑ i,monitor l (f i)) = monitor l (fun x => ∑ i,f i x) := by
  ext x y
  by_cases he : x = y
  · subst y;simp [monitor_entry,Matrix.sum_apply]
  simp [monitor_entry,Matrix.sum_apply,he]

def jamCost (e : Joint R m n) (x : Book R m n) := 2*(jamWeight e.2 * bit (marked x e))

def blockCharge (l : ℕ) (e : Joint R m n) (a : Bridge m) :=
  if a = dock then monitor l (jamCost e) else 0

def pulse (l : ℕ) (e : Joint R m n) (i : Item m) :=
  ((T*Clock.rate e.2:ℝ):ℂ) • Floor.extend R m n l (hardTerm e q hq i)

def chunk (l : ℕ) (e : Joint R m n) (a : Bridge m) :=
  (∑ i with bridge i = a,pulse hq T l e i) + blockCharge l e a

theorem chunk_star (l : ℕ) (e : Joint R m n) (a : Bridge m) : (chunk hq T l e a).IsHermitian := by
  apply IsHermitian.add
  · rw [IsHermitian,conjTranspose_sum];refine sum_congr rfl fun i _ => ?_
    rw [pulse,conjTranspose_smul,← embed_star,hard_star,Complex.star_def,Complex.conj_ofReal]
  unfold blockCharge;split
  · exact monitor_h _ _
  exact isHermitian_zero

theorem chunk_acts (P : Floor R m n l) (e : Joint R m n) (a : Bridge m) :
    Acts P.pack (P.sites e a) (chunk hq T l e a) := by
  apply Acts.add
  · rw [Acts,map_sum]
    refine Box.Supported.sum _ _ fun i hi => ?_
    rw [← (mem_filter.mp hi).2]
    exact (P.item_here hq e i).smul _
  unfold blockCharge
  split
  · subst a;apply monitor_acts
    intro x y h
    rw [jamCost,jamCost,marked,marked,flag,flag,flag,flag,
      h.data _ _ (P.both e dock).source,h.data _ _ (P.both e dock).target]
  exact Acts.zero _ _

theorem jam_small (e : Edge m n) : jamWeight e ≤ Clock.rate e := by
  by_cases h : splitEdge e = true
  · rcases e with i|(_|(_|u)) <;> first | contradiction | exact le_rfl
  rw [jamWeight,if_neg h];exact (rate_pos _).le

theorem chunk_norm (hT : 1 ≤ T) (l : ℕ) (e : Joint R m n) (a : Bridge m) :
    ‖chunk hq T l e a‖ ≤ 100*(m+1:ℝ)*T*Clock.rate e.2 := by
  have ht : 0 ≤ T := by linarith
  have hr := (rate_pos e.2).le
  have hg (i : Item m) : ‖pulse hq T l e i‖ ≤ T*Clock.rate e.2*4 := by
    rw [pulse,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((embed_norm _ _).trans (hard_norm _ _ _)) (by positivity)
  have hc : ‖blockCharge l e a‖ ≤ 2*Clock.rate e.2 := by
    unfold blockCharge
    split
    · apply monitor_norm
      intro x
      refine ⟨mul_nonneg (by norm_num) (mul_nonneg (mark_nn _) (bit_nn _)),?_⟩
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (mul_le_of_le_one_right (mark_nn _) (bit_le _)).trans (jam_small _)
    rw [norm_zero];positivity
  let S := univ.filter (fun i : Item m => bridge i = a)
  have hs : (S.card:ℝ) ≤ 20*(m+1:ℝ) :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (item_card _)
  have hh := (sum_le_sum (s := S) (fun i _ => hg i))
  rw [sum_const,nsmul_eq_mul] at hh
  have hf := hh.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans hf) hc).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_right hT hr
  have h₂ : 0 ≤ (m:ℝ)*T*Clock.rate e.2 := by positivity
  linarith


end JointAreaLaws.Router
