import GibbsDepth.ProjectionExpansion
import GibbsDepth.ExecStatement

/-!
# Programs for the phases about the kernel projections

From a path sum for the product `F` of the gates (`IsBox`), three runs of the executor give `F`, the alternating series
`G = ∑_{j ≤ J} (-P h)^j P` with `h = F† F - 1`, and `F†`. Their product is the kernel projection (`rowProj_eq_neumann`),
and one more digit of the key gives the phase `1 + (z - 1) F G F†` (`exists_phase_program`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase (synthDepth)

section Bounds
variable {N q : ℕ} [NeZero N] [NeZero q] {L k b a : ℕ} {o : Site N} {Q : Finset (Site N)}
  {X : PathSum (Rec b q) (Site N) q}

theorem norm_le_of_diagonal {B : Type*} [Fintype B] [DecidableEq B] {f : Word B q → ℂ} {d w : ℕ}
    (h : HasBlock d w 1 (diagonal f)) (i : Word B q) : ‖f i‖ ≤ 1 := by
  have h1 := h.norm_le
  rw [Matrix.l2_opNorm_diagonal] at h1
  exact (norm_le_pi_norm f i).trans h1

theorem IsBox.bounded (h : IsBox L k o a Q X) : X.Bounded where
  ini r := norm_le_of_diagonal h.coefs.ini (ofLex r)
  nxt r s := norm_le_of_diagonal h.coefs.nxt (Sum.elim (ofLex r) (ofLex s))
  fin r := norm_le_of_diagonal h.coefs.fin (ofLex r)
  op r := by
    obtain ⟨A, h1, h2⟩ := h.proc (siteOf o (lastDigits (a + a) h.le r))
    rw [h2 r rfl]
    exact (norm_embed_le _).trans ((norm_le_norm_choice A _).trans h1.norm_le)

end Bounds

section Runs
variable {R V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [LinearOrder R] [Fintype R] {X : PathSum R V q} {ζ : ℝ}

/-- Without separators the run is the sum over the paths with at most `m` records. -/
theorem PathSum.run_one (X : PathSum R V q) (ep : R → ℕ) (hep : ∀ r, ep r = 0) (ζ : ℝ) (m : ℕ) :
    X.run ep 1 1 ζ m = ∑ n ∈ range (m + 1), (ζ : ℂ) ^ n • ∑ v : Fin n → R, X.coef (List.ofFn v) • X.word (List.ofFn v) := by
  refine sum_congr rfl fun n _ => ?_
  congr 1
  refine sum_congr rfl fun v _ => ?_
  congr 1
  rw [PathSum.sepWord, List.range_one, List.map_singleton, List.prod_singleton, Matrix.one_mul, Matrix.mul_one,
    List.filter_eq_self.mpr fun r _ => by simp [hep r]]

/-- **Truncation of a run.** -/
theorem PathSum.Bounded.norm_run_sub_le (hX : X.Bounded) (ep : R → ℕ) (hep : ∀ r, ep r = 0) (hζ : 0 ≤ ζ)
    (h1 : ζ * Fintype.card R < 1) (m : ℕ) :
    ‖X.total ζ - X.run ep 1 1 ζ m‖ ≤ (ζ * Fintype.card R) ^ (m + 1) / (1 - ζ * Fintype.card R) := by
  rw [PathSum.run_one X ep hep]
  exact hX.norm_tsum_sub_le hX.norm_word_le hζ h1 m

end Runs

namespace PathSum

theorem lead_eq_fst {q e b : ℕ} (h : e ≤ e + b) (r : Rec (e + b) q) : lead h r = fst r := rfl

theorem list_prod_filter {M : Type*} [Monoid M] {I : Type*} (T : I → M) (S : I → Prop) [DecidablePred S] :
    ∀ l : List I, (∀ u ∈ l, ¬ S u → T u = 1) → (l.map T).prod = ((l.filter fun u => decide (S u)).map T).prod
  | [], _ => rfl
  | u :: l, h => by
    have ih := list_prod_filter T S l fun v hv => h v (List.mem_cons_of_mem u hv)
    by_cases hu : S u
    · rw [List.filter_cons_of_pos (by simpa using hu), List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using hu), List.map_cons, List.prod_cons, h u List.mem_cons_self hu,
        one_mul, ih]

/-- The labels of one digit, in increasing order. -/
def oneDigits (q : ℕ) : List (Rec 1 q) := (List.finRange q).map fun i => toLex fun _ => i

theorem oneDigits_pairwise (q : ℕ) : (oneDigits q).Pairwise (· < ·) := by
  rw [oneDigits, List.pairwise_map]
  refine (List.pairwise_lt_finRange q).imp fun {i j} hij => ?_
  exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _), hij⟩

theorem mem_oneDigits {q : ℕ} (u : Rec 1 q) : u ∈ oneDigits q := by
  rw [oneDigits, List.mem_map]
  refine ⟨ofLex u 0, List.mem_finRange _, ?_⟩
  refine congrArg toLex (funext fun i => ?_)
  rw [Subsingleton.elim i 0]; rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {q b : ℕ} [hq : Fact (2 ≤ q)]

/-- The label with the digit `i < 2`. -/
def partLabel (q : ℕ) [Fact (2 ≤ q)] (i : ℕ) (hi : i < 2) : Rec 1 q :=
  toLex fun _ => ⟨i, lt_of_lt_of_le hi Fact.out⟩

theorem partLabel_lt : partLabel q 0 (by norm_num) < partLabel q 1 (by norm_num) :=
  ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _), by simp [partLabel, Fin.lt_def]⟩

/-- Two path sums under the labels `0` and `1`; the other labels give no paths. -/
def two (A B : PathSum (Rec b q) V q) : Rec 1 q → PathSum (Rec b q) V q := fun u =>
  if u = partLabel q 0 (by norm_num) then A else if u = partLabel q 1 (by norm_num) then B else B.scale 0

omit hq in
theorem total_zero (X : PathSum (Rec b q) V q) : X.total 0 = 1 := by
  rw [total, tsum_eq_single [] fun l hl => ?_]
  · simp [term]
  · obtain ⟨r, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    simp [term]

theorem filter_oneDigits : ((oneDigits q).filter fun u =>
    decide (u = partLabel q 0 (by norm_num) ∨ u = partLabel q 1 (by norm_num))) =
      [partLabel q 0 (by norm_num), partLabel q 1 (by norm_num)] := by
  refine List.Perm.eq_of_pairwise' ((oneDigits_pairwise q).filter _) ?_ ?_
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, List.Pairwise.nil, and_true]
    exact partLabel_lt
  · refine (List.perm_ext_iff_of_nodup (((oneDigits_pairwise q).filter _).imp ne_of_lt) ?_).mpr ?_
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_true]
      exact ne_of_lt partLabel_lt
    · intro u
      simp only [List.mem_filter, mem_oneDigits, true_and, decide_eq_true_eq, List.mem_cons,
        List.not_mem_nil, or_false]

theorem total_two_chain {A B : PathSum (Rec b q) V q} (hA : A.Bounded) (hB : B.Bounded) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (h1 : ζ * q ^ (1 + b) < 1) :
    ((glue (two A B)).chain fst).total ζ = A.total ζ * B.total ζ := by
  have hX : (glue (two A B)).Bounded := Bounded.glue fun u => by
    unfold two; split_ifs
    · exact hA
    · exact hB
    · exact hB.scale (by simp)
  have hcard : ζ * (Fintype.card (Rec (1 + b) q) : ℝ) < 1 := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact_mod_cast h1
  rw [chain_total hX hζ hcard fst_monotone (glue_same _) (oneDigits_pairwise q) fun r => mem_oneDigits _]
  refine Eq.trans (b := ((oneDigits q).map fun u => (two A B u).total ζ).prod) ?_ ?_
  · congr 1
    refine List.map_congr_left fun u _ => ?_
    convert glue_only_total (ζ := ζ) (two A B) u
  rw [list_prod_filter _ (fun u => u = partLabel q 0 (by norm_num) ∨ u = partLabel q 1 (by norm_num)) _
    fun u _ hu => ?_, filter_oneDigits]
  · have h01 : partLabel q 1 (by norm_num) ≠ partLabel q 0 (by norm_num) := ne_of_gt partLabel_lt
    simp [two, h01]
  · push Not at hu
    simp only [two, if_neg hu.1, if_neg hu.2]
    have := total_scale (X := B) (c := 0) ζ
    rw [Complex.ofReal_zero] at this
    rw [this, mul_zero, total_zero]

/-- The epochs: every value `a < q ^ e` of the first `e` digits gives the same sum. -/
theorem sum_only_epoch {X : PathSum (Rec b q) V q} (hX : X.Bounded) {ζ : ℝ} (hζ : 0 ≤ ζ) {e : ℕ}
    (h1 : ζ * q ^ (e + b) < 1) {a : ℕ} (ha : a < q ^ e) (he : e ≤ e + b) :
    ((glue fun _ : Rec e q => X).only (fun r => digitNum (ofLex (lead he r))) a).sum ζ = X.total ζ - 1 := by
  haveI : NeZero q := ⟨by have := hq.out; omega⟩
  obtain ⟨u, hu⟩ : ∃ u : Rec e q, ∀ r : Rec (e + b) q, digitNum (ofLex (lead he r)) = a ↔ fst r = u := by
    refine ⟨toLex ((lexNum q e).symm ⟨a, ha⟩), fun r => ?_⟩
    rw [lead_eq_fst, PathSum.Coefs.digitNum_eq_lexNum]
    constructor
    · intro h
      refine congrArg toLex ((lexNum q e).injective ?_)
      rw [Equiv.apply_symm_apply]; exact Fin.ext h
    · intro h
      rw [h]; simp
  have e1 : (glue fun _ : Rec e q => X).only (fun r => digitNum (ofLex (lead he r))) a =
      (glue fun _ : Rec e q => X).only fst u := by
    simp only [only]
    congr 1
    funext r
    exact if_congr (hu r) rfl rfl
  have hXb : (glue fun _ : Rec e q => X).Bounded := Bounded.glue fun _ => hX
  have hcard : ζ * (Fintype.card (Rec (e + b) q) : ℝ) < 1 := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact_mod_cast h1
  rw [e1, eq_sub_iff_add_eq, add_comm, ← (hXb.only fst u).total_eq hζ hcard]
  convert glue_only_total (ζ := ζ) (fun _ : Rec e q => X) u

end PathSum

end GibbsDepth

namespace GibbsDepth
open WordPhase (synthDepth)

section Runs
variable {N q : ℕ} [NeZero N] [NeZero q] {L k : ℕ} [hL : LogScale q L] [hq : Fact (2 ≤ q)] {a b e : ℕ}
  {o : Site N} {Q : Finset (Site N)} {X : PathSum (Rec b q) (Site N) q}

/-- The records of `X` with the digits of the site appended. -/
def IsBox.again (h : IsBox L k o a Q X) : PathSum (Rec (b + (a + a)) q) (Site N) q :=
  X.append fun ρ => lastDigits (a + a) h.le ρ

/-- The adjoint of `X`, with the digits of the site appended. -/
def IsBox.dual (h : IsBox L k o a Q X) : PathSum (Rec (b + (a + a)) q) (Site N) q :=
  X.adj.append fun σ => PathSum.flip (lastDigits (a + a) h.le σ)

include hL hq in
theorem IsBox.isBox_again (h : IsBox L k o a Q X) (hb : b + (a + a) ≤ L ^ k) :
    IsBox L (4 * (k + 2) + 20) o a Q h.again := by
  have h2 := h.mono (show k ≤ k + 2 by omega)
  refine IsBox.relocate h2.coefs _ ?_ (fun x => h2.proc x) (hb.trans (LogScale.pow_le_pow q (by omega)))
  exact Fast.read (by simp only [Code.size_word, Fintype.card_fin, one_mul]; exact le_trans (by omega) hb)
    (fun (j : Fin (a + a)) => (⟨b - (a + a) + j.val, by have := h.le; omega⟩ : Fin b)) fun _ _ => rfl

include hL hq in
theorem IsBox.isBox_dual (h : IsBox L k o a Q X) (hb : b + (a + a) ≤ L ^ k) :
    IsBox L (4 * (k + 5) + 20) o a Q h.dual := h.adj hb

/-- The three parts of the alternating series: `F†` under the label `0`, `F` under the label `1`, as an ordered product. -/
def IsBox.hpath (h : IsBox L k o a Q X) : PathSum (Rec (1 + (b + (a + a))) q) (Site N) q :=
  (PathSum.glue (PathSum.two h.dual h.again)).chain PathSum.fst

/-- The epochs. -/
def IsBox.epochs (h : IsBox L k o a Q X) (e : ℕ) : PathSum (Rec (e + (1 + (b + (a + a)))) q) (Site N) q :=
  (PathSum.glue fun _ : Rec e q => h.hpath).alt
    (fun r => digitNum (ofLex (lead (Nat.le_add_right e (1 + (b + (a + a)))) r))) 0

include hL hq in
theorem IsBox.isBox_hpath (h : IsBox L k o a Q X) (hb : 1 + (b + (a + a)) ≤ L ^ k) :
    IsBox L (4 * (4 * (4 * (k + 5) + 20) + 30) + 48) o a Q h.hpath := by
  have h1 : ∀ u, IsBox L (4 * (k + 5) + 20) o a Q (PathSum.two h.dual h.again u) := fun u => by
    unfold PathSum.two
    split_ifs
    · exact h.isBox_dual (by omega)
    · exact (h.isBox_again (by omega)).mono (by omega)
    · exact ((h.isBox_again (by omega)).scale (c := 0) (by simp)).mono (by omega)
  have hk : L ^ k ≤ L ^ (4 * (k + 5) + 20) := LogScale.pow_le_pow q (by omega)
  have h2 := IsBox.glue h1 (by norm_num) (hb.trans hk) (by omega)
  exact h2.chain (g := 1) (by omega) (hb.trans (hk.trans (LogScale.pow_le_pow q (by omega))))

/-- The exponent of the circuits of the alternating series. -/
def epochExp (k : ℕ) : ℕ := 4 * (2 * (4 * (4 * (4 * (k + 5) + 20) + 30) + 48) + 14) + 80

include hL hq in
theorem IsBox.isBox_epochs (h : IsBox L k o a Q X) (hb : e + (1 + (b + (a + a))) ≤ L ^ k) :
    IsBox L (epochExp k) o a Q (h.epochs e) := by
  have hk : ∀ k', k ≤ k' → L ^ k ≤ L ^ k' := fun k' hk' => LogScale.pow_le_pow q hk'
  have h1 := h.isBox_hpath (le_trans (by omega) hb)
  have h2 := h1.glue_const (e := e) (hb.trans (hk _ (by omega)))
  exact h2.alt (Nat.le_add_right e _) ((le_trans (by omega) hb).trans (hk _ (by omega)))

omit hL hq in
theorem IsBox.total_again (h : IsBox L k o a Q X) (ζ : ℝ) : h.again.total ζ = X.total ζ :=
  PathSum.append_total _ _

omit hL hq in
theorem IsBox.total_dual (h : IsBox L k o a Q X) (ζ : ℝ) : h.dual.total ζ = (X.total ζ)ᴴ := by
  rw [IsBox.dual, PathSum.append_total, PathSum.adj_total]

omit hL in
theorem IsBox.total_hpath (h : IsBox L k o a Q X) {ζ : ℝ} (hζ : 0 ≤ ζ) (h1 : ζ * q ^ (1 + (b + (a + a))) < 1) :
    h.hpath.total ζ = (X.total ζ)ᴴ * X.total ζ := by
  have hb := h.bounded
  rw [IsBox.hpath, PathSum.total_two_chain (A := h.dual) (B := h.again) ((hb.adj).append _) (hb.append _) hζ h1,
    h.total_dual, h.total_again]

omit hq in
theorem digitNum_lt_pow {m : ℕ} (w : Word (Fin m) q) : digitNum w < q ^ m := by
  rw [PathSum.Coefs.digitNum_eq_lexNum]; exact (lexNum q m w).2

omit hL in
/-- **The alternating series.** -/
theorem IsBox.tsum_epochs (h : IsBox L k o a Q X) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h1 : ζ * q ^ (e + (1 + (b + (a + a)))) < 1) {P : Op (Site N) q} (hP : P * P = P) (hP1 : ‖P‖ ≤ 1) :
    ∑' l, (h.epochs e).term ((h.epochs e).sepWord (fun r => digitNum (ofLex (lead (Nat.le_add_right e _) r)))
      (q ^ e) P) ζ l =
      ∑ j ∈ range (q ^ e + 1), (-(P * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j * P := by
  have hb := h.bounded
  have hH : (h.hpath).Bounded := (PathSum.Bounded.glue fun u => by
    unfold PathSum.two; split_ifs
    · exact (hb.adj).append _
    · exact hb.append _
    · exact (hb.append _).scale (by simp)).chain _
  have hE : (PathSum.glue fun _ : Rec e q => h.hpath).Bounded := PathSum.Bounded.glue fun _ => hH
  have hq1 : (1 : ℝ) ≤ q := by have := hq.out; exact_mod_cast (show 1 ≤ q by omega)
  have h2 : ζ * q ^ (1 + (b + (a + a))) < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq1 (by omega)) hζ) h1
  have hcard : ζ * (Fintype.card (Rec (e + (1 + (b + (a + a)))) q) : ℝ) < 1 := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact_mod_cast h1
  refine PathSum.alt_total hE hζ hcard hP hP1 (fun r s hrs => ?_) (fun r => digitNum_lt_pow _) fun a' ha' => ?_
  · change (if PathSum.fst r = PathSum.fst s then _ else 0) = 0
    rw [if_neg fun h' => hrs (by rw [PathSum.lead_eq_fst, PathSum.lead_eq_fst, h'])]
  · rw [PathSum.sum_only_epoch hH hζ h1 ha', h.total_hpath hζ h2]

omit hL in
/-- Truncation of the alternating series. -/
theorem IsBox.norm_run_epochs_sub_le (h : IsBox L k o a Q X) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (h1 : ζ * q ^ (e + (1 + (b + (a + a)))) < 1) {P : Op (Site N) q} (hP : P * P = P) (hP1 : ‖P‖ ≤ 1) (m : ℕ) :
    ‖(h.epochs e).run (fun r => digitNum (ofLex (lead (Nat.le_add_right e _) r))) (q ^ e) P ζ m -
      ∑ j ∈ range (q ^ e + 1), (-(P * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j * P‖ ≤
        (ζ * q ^ (e + (1 + (b + (a + a))))) ^ (m + 1) / (1 - ζ * q ^ (e + (1 + (b + (a + a))))) := by
  have hb := h.bounded
  have hH : (h.hpath).Bounded := (PathSum.Bounded.glue fun u => by
    unfold PathSum.two; split_ifs
    · exact (hb.adj).append _
    · exact hb.append _
    · exact (hb.append _).scale (by simp)).chain _
  have hY : (h.epochs e).Bounded := (PathSum.Bounded.glue fun _ => hH).alt _ _
  have hcard : (Fintype.card (Rec (e + (1 + (b + (a + a)))) q) : ℝ) = q ^ (e + (1 + (b + (a + a)))) := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  rw [← h.tsum_epochs hζ h1 hP hP1, norm_sub_rev, ← hcard]
  exact hY.norm_tsum_sub_le (hY.norm_sepWord_le _ _ hP1) hζ (by rw [hcard]; exact h1) m

omit hL hq in
/-- Truncation of a run without epochs. -/
theorem IsBox.norm_run_sub_le {ζ : ℝ} (hX : X.Bounded) (hζ : 0 ≤ ζ) (h1 : ζ * q ^ b < 1) {ep : Rec b q → ℕ}
    (hep : ∀ r, ep r = 0) (m : ℕ) : ‖X.run ep 1 1 ζ m - X.total ζ‖ ≤ (ζ * q ^ b) ^ (m + 1) / (1 - ζ * q ^ b) := by
  have hcard : (Fintype.card (Rec b q) : ℝ) = q ^ b := by
    rw [Fintype.card_lex, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  rw [norm_sub_rev, ← hcard]
  exact hX.norm_run_sub_le ep hep hζ (by rw [hcard]; exact h1) m

end Runs

end GibbsDepth

namespace GibbsDepth
open WordPhase (synthDepth)

section Algebra
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem letterProj_empty (w : Word V q) : letterProj ∅ w = 1 := by
  rw [letterProj, ← diagonal_one]
  congr 1
  funext i
  exact if_pos fun _ h => absurd h (Finset.notMem_empty _)

theorem norm_geom_sum_le {x : Op V q} (hx : ‖x‖ ≤ 1 / 2) (n : ℕ) : ‖∑ j ∈ range n, x ^ j‖ ≤ 2 := by
  refine (norm_sum_le _ _).trans ?_
  have h3 : ∀ j, ‖x ^ j‖ ≤ (1 / 2) ^ j := fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using GateCalculus.norm_one_le (V := V) (q := q)
    · exact (norm_pow_le' x hj).trans (pow_le_pow_left₀ (norm_nonneg _) hx j)
  refine (sum_le_sum fun j _ => h3 j).trans ?_
  have := sum_geometric_two_le n
  linarith

/-- Products of three operators. -/
theorem norm_mul3_sub_le {A B C A' B' C' : Op V q} {ε a b c : ℝ} (hA : ‖A - A'‖ ≤ ε) (hB : ‖B - B'‖ ≤ ε)
    (hC : ‖C - C'‖ ≤ ε) (ha : ‖A'‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) (hb' : ‖B'‖ ≤ b) (hc' : ‖C'‖ ≤ c)
    (ha0 : 0 ≤ a) (hε : 0 ≤ ε) : ‖A * B * C - A' * B' * C'‖ ≤ ε * b * c + a * ε * c + a * b * ε := by
  have e : A * B * C - A' * B' * C' = (A - A') * B * C + A' * (B - B') * C + A' * B' * (C - C') := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have k1 : ‖(A - A') * B * C‖ ≤ ε * b * c :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul hA hb (norm_nonneg _) hε) hc (norm_nonneg _) (by positivity))
  have k2 : ‖A' * (B - B') * C‖ ≤ a * ε * c :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul ha hB (norm_nonneg _) ha0) hc (norm_nonneg _) (by positivity))
  have k3 : ‖A' * B' * (C - C')‖ ≤ a * b * ε :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul ha hb' (norm_nonneg _) ha0) hC (norm_nonneg _) (by positivity))
  exact (norm_add₃_le).trans (by linarith)

end Algebra

end GibbsDepth

namespace GibbsDepth
open WordPhase (synthDepth)
open RegionProgram

theorem norm_affine_coeffs {z : ℂ} (hz : ‖z‖ = 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 3 / 2) :
    ‖(1 / 4 : ℂ)‖ + ‖(z - 1) * β / 4‖ ≤ 1 := by
  have h4 : ‖z - 1‖ ≤ 2 := KernelPhase.norm_sub_one_le_two hz
  have e1 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have e2 : ‖(z - 1) * (β : ℂ) / 4‖ = ‖z - 1‖ * β / 4 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ0]; norm_num
  rw [e1, e2]
  nlinarith [norm_nonneg (z - 1)]

/-- The bounds of the programs for the phases. -/
def phaseC (C : ℕ) : ℕ := C + C + C + 1

set_option maxHeartbeats 1000000 in
/-- **The phase about the kernel projection from a path sum for the product of the gates.** Three runs of the executor
give `F`, the alternating series and `F†`; one more digit of the key gives the phase. -/
theorem exists_phase_program (q : ℕ) [NeZero q] (hq : 2 ≤ q) (hexec : ExecTheorem q) (κ₁ : ℝ) (hκ₁ : 0 < κ₁)
    (hκ₁' : κ₁ ≤ 1 / 2) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ C₂ a₁ : ℝ, ∃ (C : ℕ) (E₀ : ℝ),
    ∀ (N : ℕ) [NeZero N] (E ζ δ : ℝ) (a b e m k Lx : ℕ) (o : Site N) (Q J : Finset (Site N))
      (X : PathSum (Rec b q) (Site N) q) (l : List (Gate (Site N) q)) (w : Word (Site N) q) (z : ℂ),
      LogScale q Lx → E₀ ≤ E → E ^ (1 / 2 + κ₁) ≤ (min (q ^ a) N : ℕ) → ((q ^ a : ℕ) : ℝ) ≤ E ^ 2 →
      (Lx : ℝ) ^ epochExp k ≤ E ^ κ₀ → ((e + (1 + (b + (a + a))) : ℕ) : ℝ) ≤ C₂ * Real.log E →
      e + (1 + (b + (a + a))) ≤ Lx ^ k → (m : ℝ) ≤ E → 0 ≤ ζ →
      ζ * q ^ (e + (1 + (b + (a + a)))) ≤ (E ^ 4)⁻¹ → 8 ≤ E →
      2 * ((E ^ 4)⁻¹) ^ (m + 1) ≤ Real.exp (-(a₁ * E)) → Real.exp (-(a₁ * E)) ≤ 1 / 100 →
      IsBox Lx k o a Q X → Q ⊆ digitBox q a o → J ⊆ digitBox q a o → ‖gprod l - 1‖ ≤ 1 / 10 →
      ‖X.total ζ - gprod l‖ ≤ δ → δ ≤ 1 / 10 → ‖z‖ = 1 →
      ∃ P : RegionProgram N q (digitBox q a o) (phaseC C)
        (C * (min (q ^ a) N) ^ 2 / ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ ^ 2 + 1)
        (2 * (2 * (2 * ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊))) (controlDepth q (2 * (2 * ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊))
          ⌈E ^ (κ₁ / 4)⌉₊)
        ((5 * (phaseC C * (C * (min (q ^ a) N) ^ 2 / ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ ^ 2 + 1)) + 2) *
          (2 * (2 * (2 * ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊))) ^ 2),
        ‖(4 : ℂ) • P.op - phase (rowProj (gateRow l w) J) z‖ ≤
          40 * δ + 200 * Real.exp (-(a₁ * E)) + 8 * (1 / 2) ^ (q ^ e) := by
  obtain ⟨κ₀, n₀, hκ₀, hE⟩ := hexec κ₁ hκ₁ hκ₁'
  refine ⟨κ₀, hκ₀, fun C₂ a₁ => ?_⟩
  obtain ⟨C, E₀, hC⟩ := hE C₂ a₁ 1 one_pos
  refine ⟨C, E₀, fun N _ E ζ δ a b e m k Lx o Q J X l w z hL hE₀ hside hqa hLx hdig hdig' hm hζ hζq hE2 htr hε hX
    hQ hJ hF hFX hδ hz => ?_⟩
  haveI : Fact (2 ≤ q) := ⟨hq⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hE4 : (E ^ 4)⁻¹ ≤ 1 / 16 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 16 : ℝ)⁻¹ = 2 ^ 4 := by norm_num
      _ ≤ E ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have hb_le : ∀ b', b' ≤ e + (1 + (b + (a + a))) → ζ * q ^ b' ≤ (E ^ 4)⁻¹ := fun b' hb' =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 hb') hζ) hζq
  have htrunc : ∀ b', b' ≤ e + (1 + (b + (a + a))) →
      (ζ * q ^ b') ^ (m + 1) / (1 - ζ * q ^ b') ≤ Real.exp (-(a₁ * E)) := fun b' hb' => by
    have h1 := hb_le b' hb'
    have h0 : 0 ≤ ζ * q ^ b' := by positivity
    have h2 : (ζ * q ^ b') ^ (m + 1) ≤ ((E ^ 4)⁻¹) ^ (m + 1) := pow_le_pow_left₀ h0 h1 _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 (m + 1)]
  have hLx1 : 1 ≤ Lx := le_trans (by norm_num) (LogScale.le q Lx)
  have hTS : ∀ k', k' ≤ epochExp k → ((Lx ^ k' : ℕ) : ℝ) ≤ E ^ κ₀ := fun k' hk' => by
    push_cast
    exact (pow_le_pow_right₀ (by exact_mod_cast hLx1) hk').trans hLx
  have hdigs : ∀ b', b' ≤ e + (1 + (b + (a + a))) → (b' : ℝ) ≤ C₂ * Real.log E := fun b' hb' =>
    le_trans (by exact_mod_cast hb') hdig
  have hk1 : k ≤ epochExp k := by unfold epochExp; omega
  have hk3 : 4 * (k + 5) + 20 ≤ epochExp k := by unfold epochExp; omega
  -- the run for `F`
  obtain ⟨P₁, α₁, hα₁, hα₁', h1, -⟩ := hC N E ζ a b 0 m (Lx ^ k) (Lx ^ k) o X (IsBox.sitePlaces hX.le).1
    (IsBox.sitePlaces hX.le).2 (Nat.zero_le b) ∅ w hE₀ hside hqa (hTS k hk1) (hTS k hk1) (hdigs b (by omega)) hm hζ
    (hb_le b (by omega)) (empty_subset _) (hX.small hQ)
  -- the run for `F†`
  have hY := hX.isBox_dual (le_trans (by omega) hdig')
  obtain ⟨P₃, α₃, hα₃, hα₃', h3, -⟩ := hC N E ζ a (b + (a + a)) 0 m (Lx ^ (4 * (k + 5) + 20))
    (Lx ^ (4 * (k + 5) + 20)) o hX.dual (IsBox.sitePlaces hY.le).1 (IsBox.sitePlaces hY.le).2 (Nat.zero_le _) ∅ w hE₀ hside hqa
    (hTS _ hk3) (hTS _ hk3) (hdigs _ (by omega)) hm hζ (hb_le _ (by omega)) (empty_subset _) (hY.small hQ)
  -- the run for the alternating series
  have hZ := hX.isBox_epochs (e := e) hdig'
  obtain ⟨P₂, α₂, hα₂, hα₂', h2, -⟩ := hC N E ζ a (e + (1 + (b + (a + a)))) e m (Lx ^ epochExp k)
    (Lx ^ epochExp k) o (hX.epochs e) (IsBox.sitePlaces hZ.le).1 (IsBox.sitePlaces hZ.le).2 (Nat.le_add_right e _) J w hE₀ hside
    hqa (hTS _ le_rfl) (hTS _ le_rfl) (hdigs _ le_rfl) hm hζ (hb_le _ le_rfl) hJ (hZ.small hQ)
  -- the programs
  have hs1 : 1 ≤ ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [Nat.ceil_eq_zero] at h
    exact absurd h (not_le.mpr (Real.rpow_pos_of_pos (by linarith) _))
  obtain ⟨P₁', hP₁'⟩ := P₁.mono (Z' := digitBox q a o) (c' := C)
    (R' := C * (min (q ^ a) N) ^ 2 / ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ ^ 2 + 1) (s' := ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊)
    (d' := ⌈E ^ (κ₁ / 4)⌉₊) (T' := ⌊1 * ((min (q ^ a) N : ℕ) : ℝ) ^ 2⌋₊) subset_rfl le_rfl (Nat.le_succ _) le_rfl
    le_rfl le_rfl
  obtain ⟨P₂', hP₂'⟩ := P₂.mono (Z' := digitBox q a o) (c' := C)
    (R' := C * (min (q ^ a) N) ^ 2 / ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ ^ 2 + 1) (s' := ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊)
    (d' := ⌈E ^ (κ₁ / 4)⌉₊) (T' := ⌊1 * ((min (q ^ a) N : ℕ) : ℝ) ^ 2⌋₊) subset_rfl le_rfl (Nat.le_succ _) le_rfl
    le_rfl le_rfl
  obtain ⟨P₃', hP₃'⟩ := P₃.mono (Z' := digitBox q a o) (c' := C)
    (R' := C * (min (q ^ a) N) ^ 2 / ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊ ^ 2 + 1) (s' := 2 * ⌈E ^ (1 / 2 + κ₁ / 2)⌉₊)
    (d' := ⌈E ^ (κ₁ / 4)⌉₊) (T' := ⌊1 * ((min (q ^ a) N : ℕ) : ℝ) ^ 2⌋₊) subset_rfl le_rfl (Nat.le_succ _) (by omega)
    le_rfl le_rfl
  obtain ⟨P₁₂, hP₁₂⟩ := RegionProgram.mul P₁' P₂'
  obtain ⟨P₁₂₃, hP₁₂₃⟩ := RegionProgram.mul P₁₂ P₃'
  set β : ℝ := α₁ * α₂ * α₃ with hβ
  have hβ1 : 1 ≤ β := by
    have := mul_le_mul hα₁ hα₂ zero_le_one (by linarith)
    have := mul_le_mul this hα₃ zero_le_one (by nlinarith)
    simpa [hβ] using this
  have hEi : E⁻¹ ≤ 1 / 8 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hβ2 : β ≤ 3 / 2 := by
    have h1' : α₁ ≤ 9 / 8 := by linarith
    have h2' : α₂ ≤ 9 / 8 := by linarith
    have h3' : α₃ ≤ 9 / 8 := by linarith
    have : α₁ * α₂ ≤ 9 / 8 * (9 / 8) := mul_le_mul h1' h2' (by linarith) (by norm_num)
    have : α₁ * α₂ * α₃ ≤ 9 / 8 * (9 / 8) * (9 / 8) := mul_le_mul this h3' (by linarith) (by norm_num)
    rw [hβ]; linarith
  have huv := norm_affine_coeffs hz (by linarith) hβ2
  obtain ⟨P, hP⟩ := RegionProgram.affine hq P₁₂₃ (Nat.le_add_left 1 _) (by have := hs1; omega) huv
  refine ⟨P, ?_⟩
  -- the three runs and their limits
  set ε := Real.exp (-(a₁ * E))
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hb := hX.bounded
  have hζ1 : ∀ b', b' ≤ e + (1 + (b + (a + a))) → ζ * q ^ b' < 1 := fun b' hb' =>
    lt_of_le_of_lt (hb_le b' hb') (by linarith)
  have hR1 : ‖(α₁ : ℂ) • P₁.op - X.total ζ‖ ≤ 2 * ε := by
    have e1 : X.run (fun r => digitNum (lead (Nat.zero_le b) r)) (q ^ 0) (letterProj ∅ w) ζ m =
        X.run (fun r => digitNum (lead (Nat.zero_le b) r)) 1 1 ζ m := by rw [pow_zero, letterProj_empty]
    rw [e1] at h1
    have h2' := IsBox.norm_run_sub_le hb hζ (hζ1 b (by omega)) (ep := fun r => digitNum (lead (Nat.zero_le b) r))
      (fun r => by simp [digitNum]) m
    have := norm_sub_le_norm_sub_add_norm_sub ((α₁ : ℂ) • P₁.op)
      (X.run (fun r => digitNum (lead (Nat.zero_le b) r)) 1 1 ζ m) (X.total ζ)
    linarith [htrunc b (by omega)]
  have hR3 : ‖(α₃ : ℂ) • P₃.op - (X.total ζ)ᴴ‖ ≤ 2 * ε := by
    have e1 : hX.dual.run (fun r => digitNum (lead (Nat.zero_le _) r)) (q ^ 0) (letterProj ∅ w) ζ m =
        hX.dual.run (fun r => digitNum (lead (Nat.zero_le _) r)) 1 1 ζ m := by rw [pow_zero, letterProj_empty]
    rw [e1] at h3
    have h2' := IsBox.norm_run_sub_le (X := hX.dual) ((hb.adj).append _) hζ (hζ1 (b + (a + a)) (by omega))
      (ep := fun r => digitNum (lead (Nat.zero_le (b + (a + a))) r)) (fun r => by simp [digitNum]) m
    rw [hX.total_dual] at h2'
    have := norm_sub_le_norm_sub_add_norm_sub ((α₃ : ℂ) • P₃.op)
      (hX.dual.run (fun r => digitNum (lead (Nat.zero_le _) r)) 1 1 ζ m) (X.total ζ)ᴴ
    linarith [htrunc (b + (a + a)) (by omega)]
  have hR2 : ‖(α₂ : ℂ) • P₂.op - ∑ j ∈ range (q ^ e + 1),
      (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j * letterProj J w‖ ≤ 2 * ε := by
    have h2' := hX.norm_run_epochs_sub_le hζ (hζ1 _ le_rfl) (letterProj_isProj J w).sq
      (letterProj_isProj J w).norm_le_one m
    have := norm_sub_le_norm_sub_add_norm_sub ((α₂ : ℂ) • P₂.op)
      ((hX.epochs e).run (fun r => digitNum (lead (Nat.le_add_right e _) r)) (q ^ e) (letterProj J w) ζ m)
      (∑ j ∈ range (q ^ e + 1), (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j * letterProj J w)
    have h2'' : ‖(hX.epochs e).run (fun r => digitNum (lead (Nat.le_add_right e (1 + (b + (a + a)))) r)) (q ^ e)
        (letterProj J w) ζ m - ∑ j ∈ range (q ^ e + 1),
          (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j * letterProj J w‖ ≤
        (ζ * q ^ (e + (1 + (b + (a + a))))) ^ (m + 1) / (1 - ζ * q ^ (e + (1 + (b + (a + a))))) := h2'
    linarith [htrunc _ le_rfl]
  -- the product of the three runs
  have hF' : ‖X.total ζ - 1‖ ≤ 1 / 5 := by
    have := norm_add_le (X.total ζ - gprod l) (gprod l - 1)
    rw [sub_add_sub_cancel] at this
    linarith
  have hA' : ‖X.total ζ‖ ≤ 6 / 5 := by linarith [norm_le_one_add hF']
  have hC' : ‖(X.total ζ)ᴴ‖ ≤ 6 / 5 := (norm_conjTranspose_le' _).trans hA'
  have hh' : ‖(X.total ζ)ᴴ * X.total ζ - 1‖ ≤ 1 / 2 :=
    (norm_star_mul_sub_one_le hF' (by norm_num)).trans (by norm_num)
  have hP1 := (letterProj_isProj J w).norm_le_one
  have hx' : ‖-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP1).trans hh')
  have eB : ∑ j ∈ range (q ^ e + 1), (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j * letterProj J w =
      (∑ j ∈ range (q ^ e + 1), (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j) * letterProj J w :=
    (Finset.sum_mul _ _ _).symm
  have hB' : ‖(∑ j ∈ range (q ^ e + 1), (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j) *
      letterProj J w‖ ≤ 2 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hP1).trans (norm_geom_sum_le hx' _))
  rw [eB] at hR2
  have hB : ‖(α₂ : ℂ) • P₂.op‖ ≤ 3 := by
    have := norm_sub_norm_le ((α₂ : ℂ) • P₂.op) ((∑ j ∈ range (q ^ e + 1),
      (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j) * letterProj J w)
    linarith
  have hC : ‖(α₃ : ℂ) • P₃.op‖ ≤ 3 := by
    have := norm_sub_norm_le ((α₃ : ℂ) • P₃.op) (X.total ζ)ᴴ
    linarith
  have hprod := norm_mul3_sub_le hR1 hR2 hR3 hA' hB hC (hB'.trans (by norm_num)) (hC'.trans (by norm_num))
    (by norm_num) (by linarith)
  have hproj := norm_rowProj_sub_le l w J hF hFX hδ (q ^ e + 1)
  -- the phase
  have eP : (4 : ℂ) • P.op = 1 + (z - 1) • (((α₁ : ℂ) • P₁.op) * ((α₂ : ℂ) • P₂.op) * ((α₃ : ℂ) • P₃.op)) := by
    rw [hP, hP₁₂₃, hP₁₂, hP₁', hP₂', hP₃']
    simp only [smul_add, smul_smul, Matrix.smul_mul, Matrix.mul_smul, hβ]
    push_cast
    congr 1
    · norm_num
    · congr 1; ring
  have e2 : (4 : ℂ) • P.op - phase (rowProj (gateRow l w) J) z = (z - 1) •
      (((α₁ : ℂ) • P₁.op) * ((α₂ : ℂ) • P₂.op) * ((α₃ : ℂ) • P₃.op) - rowProj (gateRow l w) J) := by
    rw [eP, phase, smul_sub]; abel
  refine le_trans (le_of_eq ((congrArg norm e2).trans (norm_smul _ _))) ?_
  have h4 : ‖z - 1‖ ≤ 2 := KernelPhase.norm_sub_one_le_two hz
  have h5 := norm_sub_le_norm_sub_add_norm_sub
    (((α₁ : ℂ) • P₁.op) * ((α₂ : ℂ) • P₂.op) * ((α₃ : ℂ) • P₃.op))
    (X.total ζ * ((∑ j ∈ range (q ^ e + 1), (-(letterProj J w * ((X.total ζ)ᴴ * X.total ζ - 1))) ^ j) *
      letterProj J w) * (X.total ζ)ᴴ) (rowProj (gateRow l w) J)
  rw [norm_sub_rev (X.total ζ * _ * _)] at h5
  have h6 : (1 / 2 : ℝ) ^ (q ^ e + 1) ≤ (1 / 2) ^ (q ^ e) := pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_succ _)
  have h7 : (0 : ℝ) ≤ (1 / 2) ^ (q ^ e) := by positivity
  have h8 := norm_nonneg (z - 1)
  have h9 : ‖(((α₁ : ℂ) • P₁.op) * ((α₂ : ℂ) • P₂.op) * ((α₃ : ℂ) • P₃.op)) - rowProj (gateRow l w) J‖ ≤
      40 * ε + 20 * δ + 4 * (1 / 2) ^ (q ^ e) := by linarith
  calc ‖z - 1‖ * ‖((α₁ : ℂ) • P₁.op) * ((α₂ : ℂ) • P₂.op) * ((α₃ : ℂ) • P₃.op) - rowProj (gateRow l w) J‖
      ≤ 2 * (40 * ε + 20 * δ + 4 * (1 / 2) ^ (q ^ e)) := mul_le_mul h4 h9 (norm_nonneg _) (by norm_num)
    _ ≤ 40 * δ + 200 * ε + 8 * (1 / 2) ^ (q ^ e) := by linarith

end GibbsDepth
