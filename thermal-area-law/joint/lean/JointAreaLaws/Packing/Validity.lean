import JointAreaLaws.Packing.Terms

/-! Pairing the two orders of the local basis labels proves Hermiticity before embedding. The total mass bound is independent of the ordering of the records. -/
noncomputable section
namespace JointAreaLaws.Packing
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Input Lower Bits Segment
variable {d R k m : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (S : Source d R)

theorem reflected (Z : S.Λ.Region) (u : Pair d R) :
    star (scalar S Z u) = scalar S Z u.swap := by
  have he : valid d (S.table Z).1.length u.swap ↔ valid d (S.table Z).1.length u :=
    and_comm
  simp only [scalar,Table.energy,pad,he]
  split
  · simp only [symmetric,Input.adj,Code.Gaussian.value_times,Code.Gaussian.value_real,
      Code.Gaussian.add,Code.Gaussian.value_conj,star_mul',star_add,star_star,
      Prod.fst_swap,Prod.snd_swap]
    simp [add_comm]
  simp

def expense (d R k : ℕ) :=
  2 * span R k * many R * components d (regionCap R) * 3

def conjugates (F : Func d R k m A) :=
  ∀ l,∀ u : Pair d R, (F (family S.Λ u l R k m))ᴴ = F (family S.Λ u.swap l R k m)
def bounded (F : Func d R k m A) :=
  ∀ l,∀ u : Pair d R, ‖F (family S.Λ u l R k m)‖ ≤ 1

omit [Fintype A] [DecidableEq A] in
theorem symmetric_sum (q : ℕ) {F : Func d R k m A} (hf : conjugates S F) :
    (Step.mat (terms S q F)).IsHermitian := by
  rw [matrix]
  apply Field.sum_h _ _
  intro Z
  rw [IsHermitian,conjTranspose_sum]
  exact Fintype.sum_equiv (prodComm _ _) _ _ fun u => by
    rw [conjTranspose_smul,reflected,hf];rfl

omit [Fintype A] [DecidableEq A] in
theorem mass_bound (h : Shape R k S.Λ.length m) (q : ℕ) (F : Func d R k m A) :
    Step.mass (terms S q F) ≤ expense d R k * (S.B:ℝ) := by
  rw [amount]
  apply (sum_le_sum (g := fun _ => ∑ _ : Pair d R, 3*(S.B:ℝ))
    (fun Z _ => sum_le_sum fun u _ => S.coefficient Z u)).trans
  rw [sum_const,sum_const,card_univ,pair_card,nsmul_eq_mul,nsmul_eq_mul,
      List.toFinset_card_of_nodup (show (bin S k m q).Nodup from S.once.filter _)]
  have hn : 0 < (S.B:ℝ) := beta_pos _ S.positive
  apply (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (bin_max S h q)) (by positivity)).trans
  unfold expense;push_cast;exact le_of_eq (by ring)

theorem link_bound (h : Shape R k S.Λ.length m) (q : ℕ)
    {F : Func d R k m (A × A)} (hs : conjugates S F) (hb : bounded S F) :
    linkOK (Step.mat (terms S q F)) (expense d R k * (S.B:ℝ)) := by
  refine ⟨symmetric_sum S q hs,?_⟩
  apply le_trans _ (mass_bound S h q F)
  rw [matrix,amount]
  apply (norm_sum_le _ _).trans;apply sum_le_sum
  intro Z _
  apply (norm_sum_le _ _).trans;apply sum_le_sum
  intro u _
  rw [norm_smul];exact mul_le_of_le_one_right (norm_nonneg _) (hb _ _)

theorem block_bound (h : Shape R k S.Λ.length m) (q : ℕ) (j : Fin m) (w : Fin 3) :
    blockOK (terms S q (fun V : Family (Letter d R) k m => piece V j w))
      (expense d R k * (S.B:ℝ)) := by
  refine ⟨?_,symmetric_sum _ _ (fun l u => section_star S.Λ l u j w R k),mass_bound S h q _⟩
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨Z,hz,he'⟩ := List.mem_map.mp (member he)
  unfold draw
  rw [← he']
  have hl := short S ((in_bin S).mp hz).1
  exact ⟨section_link S.Λ e.2 h hl _ _,section_small S.Λ (sites Z) e.2 j w R k⟩

def circuit (S : Source d R) (k : ℕ) (j : Fin m) :
    Row (Letter d R) (fun _ : Fin k => Letter d R) where
  first := terms S (6*j.val+2*(0:Fin 3).val) (fun V => piece V j 0)
  core := terms S (6*j.val+2*(1:Fin 3).val) (fun V => piece V j 1)
  last := terms S (6*j.val+2*(2:Fin 3).val) (fun V => piece V j 2)
  west := Step.mat (terms (k := k) S (6*j.val+1) (fun V => towardsWest V j))
  east := Step.mat (terms (k := k) S (6*j.val+3) (fun V => towardsEast V j))
  bond := Step.mat (terms (k := k) S (6*j.val+5) (fun V => bridge V j))

theorem circuit_ok (h : Shape R k S.Λ.length m) (j : Fin m) :
    (circuit S k j).Valid (expense d R k * (S.B:ℝ)) := by
  refine ⟨block_bound S h _ j 0,block_bound S h _ j 1,block_bound S h _ j 2,?_,?_,?_⟩
  · apply link_bound S h _ (F := fun V => towardsWest V j)
    · intro l u;simp only [towardsWest,family,conjTranspose_kronecker,plate_star]
    intro l u;exact kron_small (plate_small ..) (plate_small ..)
  · apply link_bound S h _ (F := fun V => towardsEast V j)
    · intro l u;simp only [towardsEast,family,conjTranspose_kronecker,plate_star]
    intro l u;exact kron_small (plate_small ..) (plate_small ..)
  apply link_bound S h _ (F := fun V => bridge V j)
  · intro l u;simp only [bridge,family,conjTranspose_kronecker,plate_star]
  intro l u;exact kron_small (plate_small ..) (plate_small ..)


end JointAreaLaws.Packing
