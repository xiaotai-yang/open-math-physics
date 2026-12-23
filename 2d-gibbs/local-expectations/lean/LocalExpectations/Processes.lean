import LocalExpectations.Chain
import LocalExpectations.TotalVariation

/-!
# Independent draws and random processes

**Independent draws.** `piLaw n p` is the law of `n` independent draws from the laws `p i`. `hoeffding` is
Hoeffding's inequality for a sum of functions of the draws. With `X i x = w i * x` this is the case of a sum
with weights.

**Processes.** A process has states in a type `σ`, for example the memory of a machine. In the step `j` it
goes from `s` to a state with the law `K j s`.
* `processPath n K s` is the law of the states at the times `0, …, n`, and `processLaw n K s` is the law of
  the last state. The law `pathLaw` of a chain is a special case (`pathLaw_eq_processPath`).
* `tv_processPath_map_le`, `tv_processLaw_map_le`: **replacing the steps**. The states of one process stand
  for the states of another process, and every step from an allowed state is within `η j` in total
  variation. Then the laws of the two paths, and of the two last states, are within `∑ j, η j`.
* `tv_pathLaw_le`: replacing each of `n` steps of a chain by one within `η` changes the law of the path by
  at most `n η`.
* `hoeffding_process`: Hoeffding's inequality for the sum of the changes of a quantity along a process,
  after the subtraction of the conditional means. The changes need not be independent.
-/

noncomputable section
open scoped ENNReal

namespace LocalExpectations
open TV

variable {α β γ σ Ω : Type*}

/-! ### Hoeffding's lemma and tail bounds -/

section Hoeffding
variable {p : PMF α} {X S : α → ℝ} {b v t : ℝ}

theorem TV.emean_ofReal_nonneg (h0 : ∀ a, 0 ≤ X a) (h : ∀ a ∈ p.support, |X a| ≤ b) :
    (emean p fun a => ENNReal.ofReal (X a)) = ENNReal.ofReal (expect p X) := by
  have hfin : (emean p fun a => ENNReal.ofReal (X a)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := b)) ?_
    rw [← emean_const p (ENNReal.ofReal b)]
    exact emean_mono fun a ha => ENNReal.ofReal_le_ofReal (abs_le.mp (h a ha)).2
  have h1 : expect p X = (emean p fun a => ENNReal.ofReal (X a)).toReal := by
    rw [emean, ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top]
    exact tsum_congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 a)]
  rw [h1, ENNReal.ofReal_toReal hfin]

/-- **Hoeffding's lemma** for a law. -/
theorem TV.emean_exp_le (hX : ∀ a ∈ p.support, |X a| ≤ b) (l : ℝ) :
    (emean p fun a => ENNReal.ofReal (Real.exp (l * (X a - expect p X)))) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * b ^ 2 / 2)) := by
  letI : MeasurableSpace α := ⊤
  haveI : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have hm : AEMeasurable X p.toMeasure := Measurable.aemeasurable fun _ _ => trivial
  have hb : ∀ᵐ a ∂p.toMeasure, X a ∈ Set.Icc (-b) b := by
    rw [MeasureTheory.ae_iff]
    refine (PMF.toMeasure_apply_eq_zero_iff p MeasurableSpace.measurableSet_top).mpr ?_
    exact Set.disjoint_left.mpr fun a ha h => h (abs_le.mp (hX a ha))
  have hint : ∫ a, X a ∂p.toMeasure = expect p X :=
    p.integral_eq_tsum X (MeasureTheory.Integrable.of_mem_Icc (-b) b hm hb)
  have H := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hm hb
  have h1 := H.mgf_le l
  rw [ProbabilityTheory.mgf, p.integral_eq_tsum _ (H.integrable_exp_mul l), hint] at h1
  have hc : (((‖b - -b‖₊ / 2) ^ 2 : NNReal) : ℝ) = b ^ 2 := by
    push_cast
    rw [sub_neg_eq_add, Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hc] at h1
  have hbd : ∀ a ∈ p.support, |Real.exp (l * (X a - expect p X))| ≤ Real.exp (|l| * (2 * b)) := fun a ha => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg l)
    have h2 := abs_le.mp (hX a ha)
    have h3 := abs_le.mp (abs_expect_le hX)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [emean_ofReal_nonneg (fun a => (Real.exp_pos _).le) hbd]
  refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
  ring_nf

/-- The tail bound that follows from a bound on the exponential moments. -/
theorem TV.prob_abs_ge_le (hS : ∀ l : ℝ, (emean p fun a => ENNReal.ofReal (Real.exp (l * S a))) ≤
    ENNReal.ofReal (Real.exp (l ^ 2 * v / 2))) (hv : 0 ≤ v) (ht : 0 ≤ t) :
    prob p {a | t ≤ |S a|} ≤ 2 * Real.exp (-(t ^ 2 / (2 * v))) := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [mul_zero, div_zero, neg_zero, Real.exp_zero]
    linarith [prob_le_one p {a | t ≤ |S a|}]
  have key : ∀ e : ℝ, e ^ 2 = 1 → prob p {a | t ≤ e * S a} ≤ Real.exp (-(t ^ 2 / (2 * v))) := fun e he => by
    have h1 : p.toOuterMeasure {a | t ≤ e * S a} ≤
        emean p fun a => ENNReal.ofReal (Real.exp (-(t ^ 2 / v))) *
          ENNReal.ofReal (Real.exp (e * (t / v) * S a)) :=
      outer_le_emean fun a _ ha => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        have h2 : t / v * t ≤ t / v * (e * S a) := mul_le_mul_of_nonneg_left ha (by positivity)
        have h3 : t ^ 2 / v = t / v * t := by ring
        rw [h3]
        linarith
    rw [emean_mul_left] at h1
    have h4 := h1.trans (mul_le_mul_right (hS (e * (t / v))) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ofReal_prob,
      ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at h4
    refine h4.trans (le_of_eq (congrArg _ ?_))
    rw [mul_pow, he]
    field_simp
    ring
  have h1 := key 1 (by norm_num)
  have h2 := key (-1) (by norm_num)
  refine (prob_mono (B := {a | t ≤ 1 * S a} ∪ {a | t ≤ -1 * S a}) fun a _ ha => ?_).trans
    ((prob_union_le _ _ _).trans (by linarith))
  rcases le_abs.mp (show t ≤ |S a| from ha) with h | h
  · exact Or.inl (by rwa [Set.mem_setOf_eq, one_mul])
  · exact Or.inr (by rwa [Set.mem_setOf_eq, neg_one_mul])

end Hoeffding

/-! ### Independent draws -/

/-- The law of independent draws from the laws `p i`. -/
def piLaw : (n : ℕ) → (Fin n → PMF β) → PMF (Fin n → β)
  | 0, _ => PMF.pure fun i => i.elim0
  | n + 1, p => (p 0).bind fun b => (piLaw n fun i => p i.succ).map (Fin.cons b)

theorem mem_support_piLaw {n : ℕ} {p : Fin n → PMF β} {x : Fin n → β} (h : x ∈ (piLaw n p).support)
    (i : Fin n) :
    x i ∈ (p i).support := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [piLaw, PMF.mem_support_bind_iff] at h
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    refine Fin.cases hb (fun j => ?_) i
    rw [Fin.cons_succ]
    exact ih hy j

theorem TV.emean_piLaw_exp_le {n : ℕ} {p : Fin n → PMF β} {X : Fin n → β → ℝ} {b : Fin n → ℝ}
    (hX : ∀ i, ∀ a ∈ (p i).support, |X i a| ≤ b i) (l : ℝ) :
    (emean (piLaw n p) fun x => ENNReal.ofReal (Real.exp (l * ∑ i, (X i (x i) - expect (p i) (X i))))) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * (∑ i, b i ^ 2) / 2)) := by
  induction n with
  | zero => rw [piLaw, emean_pure]; simp
  | succ n ih =>
    have ih := ih (p := fun i => p i.succ) (X := fun i => X i.succ) (b := fun i => b i.succ)
      fun i => hX i.succ
    rw [piLaw, emean_bind]
    have h1 (a : β) : (emean ((piLaw n fun i => p i.succ).map (Fin.cons a)) fun x : Fin (n + 1) → β =>
        ENNReal.ofReal (Real.exp (l * ∑ i, (X i (x i) - expect (p i) (X i))))) ≤
          ENNReal.ofReal (Real.exp (l ^ 2 * (∑ i : Fin n, b i.succ ^ 2) / 2)) *
            ENNReal.ofReal (Real.exp (l * (X 0 a - expect (p 0) (X 0)))) := by
      rw [emean_map]
      refine le_trans (le_of_eq ?_) (mul_le_mul_left ih _)
      rw [mul_comm, ← emean_mul_left]
      refine emean_congr fun x _ => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_succ, Fin.cons_zero, mul_add]
      simp only [Fin.cons_succ]
    refine (emean_mono fun a _ => h1 a).trans ?_
    rw [emean_mul_left]
    refine (mul_le_mul_right (emean_exp_le (hX 0) l) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_succ]
    congr 2
    ring

/-- **Hoeffding's inequality** for a sum of functions of independent draws, with `|X i| ≤ b i`. -/
theorem hoeffding {n : ℕ} {p : Fin n → PMF β} {X : Fin n → β → ℝ} {b : Fin n → ℝ} {t : ℝ}
    (hX : ∀ i, ∀ a ∈ (p i).support, |X i a| ≤ b i) (ht : 0 ≤ t) :
    prob (piLaw n p) {x | t ≤ |∑ i, (X i (x i) - expect (p i) (X i))|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * ∑ i, b i ^ 2))) :=
  prob_abs_ge_le (emean_piLaw_exp_le hX) (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht

/-! ### Random processes -/

/-- The law of the states `s, s₁, …, sₙ` of a process that goes from `s_j` to `s_{j+1}` with the law `K j
s_j`. -/
def processPath : (n : ℕ) → (ℕ → σ → PMF σ) → σ → PMF (Fin (n + 1) → σ)
  | 0, _, s => PMF.pure fun _ => s
  | n + 1, K, s => (K 0 s).bind fun t => (processPath n (fun j => K (j + 1)) t).map fun ω => Fin.cons s ω

/-- The law of the last state of the process. -/
def processLaw : (n : ℕ) → (ℕ → σ → PMF σ) → σ → PMF σ
  | 0, _, s => PMF.pure s
  | n + 1, K, s => (K 0 s).bind (processLaw n fun j => K (j + 1))

section Process
variable {n : ℕ} {K K' : ℕ → σ → PMF σ} {s : σ}

theorem processPath_zero {ω : Fin (n + 1) → σ} (h : ω ∈ (processPath n K s).support) : ω 0 = s := by
  cases n with
  | zero => rw [processPath, PMF.mem_support_pure_iff] at h; rw [h]
  | succ n =>
    rw [processPath, PMF.mem_support_bind_iff] at h
    obtain ⟨t, -, h⟩ := h
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    rfl

/-- The last state of the path has the law `processLaw`. -/
theorem processPath_last (n : ℕ) (K : ℕ → σ → PMF σ) (s : σ) :
    (processPath n K s).map (fun ω => ω (Fin.last n)) = processLaw n K s := by
  induction n generalizing K s with
  | zero => rw [processPath, processLaw, PMF.pure_map]
  | succ n ih =>
    rw [processPath, processLaw, PMF.map_bind]
    refine congrArg _ (funext fun t => ?_)
    rw [← ih, PMF.map_comp]
    rfl

/-- The last step can be separated. -/
theorem processLaw_succ (n : ℕ) (K : ℕ → σ → PMF σ) (s : σ) :
    processLaw (n + 1) K s = (processLaw n K s).bind (K n) := by
  induction n generalizing K s with
  | zero =>
    rw [processLaw, processLaw, PMF.pure_bind]
    exact (congrArg _ (funext fun t => rfl)).trans (PMF.bind_pure _)
  | succ n ih =>
    rw [processLaw, processLaw, PMF.bind_bind]
    exact congrArg _ (funext fun t => ih _ t)

/-- The path without its last state is the path of the first steps. -/
theorem processPath_init (n : ℕ) (K : ℕ → σ → PMF σ) (s : σ) :
    (processPath (n + 1) K s).map (fun ω j => ω j.castSucc) = processPath n K s := by
  induction n generalizing K s with
  | zero =>
    have h (t : σ) : ((processPath 0 (fun j => K (j + 1)) t).map fun ω => (Fin.cons s ω : Fin 2 → σ)).map
        (fun ω j => ω (Fin.castSucc j)) = PMF.pure fun _ : Fin 1 => s := by
      rw [processPath, PMF.pure_map, PMF.pure_map]
      refine congrArg _ (funext fun j => ?_)
      rw [show j = 0 from Fin.ext (by omega)]
      rfl
    refine (PMF.map_bind _ _ _).trans ?_
    simp only [h, PMF.bind_const]
    rfl
  | succ n ih =>
    rw [processPath, PMF.map_bind, processPath]
    refine congrArg _ (funext fun t => ?_)
    rw [← ih, PMF.map_comp, PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun ω => funext fun j => ?_)
    refine Fin.cases rfl (fun j => ?_) j
    rfl

theorem pathLaw_eq_processPath (P : Ω → PMF Ω) (n : ℕ) (z : Ω) :
    pathLaw P n z = processPath n (fun _ => P) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [pathLaw, processPath]
    exact congrArg _ (funext fun y => by rw [ih])

/-- **Replacing the steps of a process.** The states `s` of the first process stand for the states `d s` of
the second one. If the steps `j < n` from the states allowed by `G j` are within `η j`, then the laws of the
paths are within the sum of the `η j`. -/
theorem tv_processPath_map_le {P : ℕ → Ω → PMF Ω} {G : ℕ → σ → Prop} {η : ℕ → ℝ} (d : σ → Ω)
    (h : ∀ j < n, ∀ s, G j s → (∀ t ∈ (K j s).support, G (j + 1) t) ∧ tv ((K j s).map d) (P j (d s)) ≤ η j)
    (hs : G 0 s) :
    tv ((processPath n K s).map fun ω j => d (ω j)) (processPath n P (d s)) ≤ ∑ j ∈ Finset.range n, η j := by
  induction n generalizing K P G η s with
  | zero => rw [processPath, processPath, PMF.pure_map, tv_self, Finset.sum_range_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h 0 n.succ_pos s hs
    have ih := fun t (ht : t ∈ (K 0 s).support) => ih (K := fun j => K (j + 1)) (P := fun j => P (j + 1))
      (G := fun j => G (j + 1)) (η := fun j => η (j + 1)) (s := t) (fun j hj => h (j + 1) (by omega))
      (h1 t ht)
    let F : Ω → PMF (Fin (n + 2) → Ω) := fun y =>
      (processPath n (fun j => P (j + 1)) y).map fun ω => Fin.cons (d s) ω
    have e : (processPath (n + 1) K s).map (fun ω j => d (ω j)) = (K 0 s).bind fun t =>
        ((processPath n (fun j => K (j + 1)) t).map fun ω j => d (ω j)).map
          fun ω => (Fin.cons (d s) ω : Fin (n + 2) → Ω) := by
      rw [processPath, PMF.map_bind]
      refine congrArg _ (funext fun t => ?_)
      rw [PMF.map_comp, PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun ω => funext fun j => ?_)
      exact Fin.cases rfl (fun j => rfl) j
    rw [e, processPath, Finset.sum_range_succ']
    refine (tv_triangle _ ((K 0 s).bind fun t => F (d t)) _).trans (add_le_add ?_ ?_)
    · exact tv_bind_right_le fun t ht => (tv_map_le _ _ _).trans (ih t ht)
    · have e2 : ((K 0 s).bind fun t => F (d t)) = ((K 0 s).map d).bind F := by
        rw [PMF.bind_map]
        rfl
      rw [e2]
      exact (tv_bind_left_le _ _ F).trans h2

/-- **Replacing the steps**, for the law of the last state. -/
theorem tv_processLaw_map_le {P : ℕ → Ω → PMF Ω} {G : ℕ → σ → Prop} {η : ℕ → ℝ} (d : σ → Ω)
    (h : ∀ j < n, ∀ s, G j s → (∀ t ∈ (K j s).support, G (j + 1) t) ∧ tv ((K j s).map d) (P j (d s)) ≤ η j)
    (hs : G 0 s) : tv ((processLaw n K s).map d) (processLaw n P (d s)) ≤ ∑ j ∈ Finset.range n, η j := by
  have h1 := (tv_map_le _ _ fun ω : Fin (n + 1) → Ω => ω (Fin.last n)).trans (tv_processPath_map_le d h hs)
  rw [processPath_last, PMF.map_comp] at h1
  rwa [← processPath_last, PMF.map_comp]

/-- **Replacing each of `n` steps of a chain** by one within `η` changes the law of the path by at most `n
η`. -/
theorem tv_pathLaw_le {P Q : Ω → PMF Ω} {η : ℝ} (h : ∀ z, tv (Q z) (P z) ≤ η) (n : ℕ) (z : Ω) :
    tv (pathLaw Q n z) (pathLaw P n z) ≤ n * η := by
  have h1 := tv_processPath_map_le (n := n) (K := fun _ => Q) (P := fun _ => P) (G := fun _ _ => True)
    (η := fun _ => η) (s := z) id (fun j _ s _ => ⟨fun _ _ => trivial, by rw [PMF.map_id]; exact h s⟩) trivial
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  rw [pathLaw_eq_processPath, pathLaw_eq_processPath]
  have e : (processPath n (fun _ => Q) z).map (fun ω j => id (ω j)) = processPath n (fun _ => Q) z :=
    PMF.map_id _
  rwa [e] at h1

/-- The exponential moments of a sum of increments along a process, after the subtraction of their
conditional means. -/
theorem TV.emean_processPath_exp_le {G : ℕ → σ → Prop} {x : ℕ → σ → σ → ℝ} {b : ℕ → ℝ}
    (h : ∀ j < n, ∀ s, G j s → ∀ t ∈ (K j s).support, G (j + 1) t ∧ |x j s t| ≤ b j) (hs : G 0 s) (l : ℝ) :
    (emean (processPath n K s) fun ω => ENNReal.ofReal (Real.exp (l * ∑ j : Fin n,
      (x j (ω j.castSucc) (ω j.succ) - expect (K j (ω j.castSucc)) (x j (ω j.castSucc)))))) ≤
      ENNReal.ofReal (Real.exp (l ^ 2 * (∑ j ∈ Finset.range n, b j ^ 2) / 2)) := by
  induction n generalizing K G x b s with
  | zero => rw [processPath, emean_pure]; simp
  | succ n ih =>
    have h0 := h 0 n.succ_pos s hs
    have ih := fun t (ht : t ∈ (K 0 s).support) => ih (K := fun j => K (j + 1)) (G := fun j => G (j + 1))
      (x := fun j => x (j + 1)) (b := fun j => b (j + 1)) (s := t) (fun j hj => h (j + 1) (by omega))
      (h0 t ht).1
    rw [processPath, emean_bind]
    have h1 (t : σ) (ht : t ∈ (K 0 s).support) :
        (emean ((processPath n (fun j => K (j + 1)) t).map fun ω => (Fin.cons s ω : Fin (n + 2) → σ)) fun ω =>
          ENNReal.ofReal (Real.exp (l * ∑ j : Fin (n + 1),
            (x j (ω j.castSucc) (ω j.succ) - expect (K j (ω j.castSucc)) (x j (ω j.castSucc)))))) ≤
          ENNReal.ofReal (Real.exp (l ^ 2 * (∑ j ∈ Finset.range n, b (j + 1) ^ 2) / 2)) *
            ENNReal.ofReal (Real.exp (l * (x 0 s t - expect (K 0 s) (x 0 s)))) := by
      rw [emean_map]
      refine le_trans (le_of_eq ?_) (mul_le_mul_left (ih t ht) _)
      rw [mul_comm, ← emean_mul_left]
      refine emean_congr fun ω hω => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Fin.sum_univ_succ, mul_add,
        ← processPath_zero hω]
      rfl
    refine (emean_mono h1).trans ?_
    rw [emean_mul_left]
    refine (mul_le_mul_right (emean_exp_le (fun t ht => (h0 t ht).2) l) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ']
    congr 2
    ring

/-- **Hoeffding's inequality along a process.** The increment `x j s t` of the step `j` from `s` to `t` is
at most `b j` in modulus. The sum of the increments differs from the sum of their conditional means, given
the state before the step, by `t` or more with probability at most `2 exp (- t² / (2 ∑ b_j²))`. -/
theorem hoeffding_process {G : ℕ → σ → Prop} {x : ℕ → σ → σ → ℝ} {b : ℕ → ℝ} {t : ℝ}
    (h : ∀ j < n, ∀ s, G j s → ∀ t ∈ (K j s).support, G (j + 1) t ∧ |x j s t| ≤ b j) (hs : G 0 s)
    (ht : 0 ≤ t) :
    prob (processPath n K s) {ω | t ≤ |∑ j : Fin n,
      (x j (ω j.castSucc) (ω j.succ) - expect (K j (ω j.castSucc)) (x j (ω j.castSucc)))|} ≤
      2 * Real.exp (-(t ^ 2 / (2 * ∑ j ∈ Finset.range n, b j ^ 2))) :=
  prob_abs_ge_le (emean_processPath_exp_le h hs) (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht

/-- All states of the path are allowed. -/
theorem processPath_mem {G : ℕ → σ → Prop}
    (h : ∀ j < n, ∀ s, G j s → ∀ t ∈ (K j s).support, G (j + 1) t) (hs : G 0 s)
    {ω : Fin (n + 1) → σ} (hω : ω ∈ (processPath n K s).support) (j : Fin (n + 1)) : G j (ω j) := by
  induction n generalizing K G s with
  | zero => rw [show j = 0 from Fin.ext (by omega), processPath_zero hω]; exact hs
  | succ n ih =>
    rw [processPath, PMF.mem_support_bind_iff] at hω
    obtain ⟨t, ht, hω⟩ := hω
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hω
    refine Fin.cases hs (fun j => ?_) j
    have := ih (K := fun j => K (j + 1)) (G := fun j => G (j + 1)) (fun j hj => h (j + 1) (by omega))
      (h 0 n.succ_pos s hs t ht) hy j
    exact this

/-- Each step of the path is possible. -/
theorem processPath_step {ω : Fin (n + 1) → σ} (hω : ω ∈ (processPath n K s).support) (j : Fin n) :
    ω j.succ ∈ (K j (ω j.castSucc)).support := by
  induction n generalizing K s with
  | zero => exact j.elim0
  | succ n ih =>
    rw [processPath, PMF.mem_support_bind_iff] at hω
    obtain ⟨t, ht, hω⟩ := hω
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hω
    refine Fin.cases ?_ (fun j => ?_) j
    · have := processPath_zero hy
      change y 0 ∈ (K 0 s).support
      rwa [this]
    · exact ih (K := fun j => K (j + 1)) hy j

end Process

end LocalExpectations
