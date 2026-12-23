import LocalExpectations.QueryCircuits
import LocalExpectations.MainLoop

/-!
# The program for a query

`Rules.exists_query`: the program computes the mean of the observable in the branch with the label in the
memory, up to a constant times the accuracy of the rules. It goes through all nonempty sets of sites. For
each set it computes the row of the table from the coordinates in the memory, and the interpreter runs the
circuits of this row. For a set that is not a cluster the results are not used. Then the last circuit
combines the means for the clusters.

The result does not depend on the coins. The program changes neither the input nor the label.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator

namespace LocalExpectations

open Source FixedPoint Program

namespace Rules
variable {L R k : ℕ} [NeZero L] {b : ℝ} {p : ℕ} {Λ η : ℝ} {𝓡 : Rules L R k b p Λ η}
  {lay : Layout L R k (width b p)} {label : Fin 𝓡.d → ℕ} {N₀ N : ℕ}

/-- The same data with another memory that has the same input digits. -/
def withMem (h : 𝓡.Below lay label N₀) (v : Admissible lay) (m : Mem) (hm : ∀ a < N₀, m a = v.m a) :
    Admissible lay :=
  { v with
    m := m
    holds := v.holds.congr (fun e i => hm _ (h.entry e i)) fun c i => hm _ (h.coord c i) }

theorem inputOf_withMem (h : 𝓡.Below lay label N₀) (v : Admissible lay) (m : Mem)
    (hm : ∀ a < N₀, m a = v.m a) : 𝓡.inputOf label (withMem h v m hm) = 𝓡.inputOf label v :=
  InputShape.read_congr (fun e i => hm _ (h.entry e i)) fun f => hm _ (h.label f)

theorem meanOf_withMem (h : 𝓡.Below lay label N₀) (v : Admissible lay) (m : Mem) (hm : ∀ a < N₀, m a = v.m a)
    (O : Op (Site L) 2) : 𝓡.meanOf label (withMem h v m hm) O = 𝓡.meanOf label v O := by
  rw [meanOf, meanOf, inputOf_withMem]

/-- **The addresses for a query**: the means for all sets of sites, the register for a row of the table, and
the result. -/
structure QueryPlaces (𝓡 : Rules L R k b p Λ η) (o N₀ N : ℕ) where
  res : Finset (Fin k) → Part k → Fin (𝓡.prec + 4) → ℕ
  row : RowBit L k o → ℕ
  out : Fin (𝓡.outDigits + 2 * k + 3) → ℕ
  injective : Function.Injective (Sum.elim (fun q : Finset (Fin k) × Part k × Fin (𝓡.prec + 4) =>
      res q.1 q.2.1 q.2.2)
    (Sum.elim row out))
  res_ge : ∀ g c i, N₀ ≤ res g c i
  res_lt : ∀ g c i, res g c i < N
  row_ge : ∀ x, N₀ ≤ row x
  row_lt : ∀ x, row x < N
  out_ge : ∀ i, N₀ ≤ out i
  out_lt : ∀ i, out i < N

namespace QueryPlaces
variable {o : ℕ} (pl : QueryPlaces 𝓡 o N₀ N)

theorem res_inj {g g' : Finset (Fin k)} {c c' : Part k} {i i' : Fin (𝓡.prec + 4)}
    (h : pl.res g c i = pl.res g' c' i') : g = g' ∧ c = c' ∧ i = i' := by
  have h1 := Sum.inl.inj (@pl.injective (.inl (g, c, i)) (.inl (g', c', i')) h)
  exact ⟨congrArg (·.1) h1, congrArg (·.2.1) h1, congrArg (·.2.2) h1⟩

theorem row_injective : Function.Injective pl.row := fun x x' h =>
  Sum.inl.inj (Sum.inr.inj (@pl.injective (.inr (.inl x)) (.inr (.inl x')) h))

theorem out_injective : Function.Injective pl.out := fun x x' h =>
  Sum.inr.inj (Sum.inr.inj (@pl.injective (.inr (.inr x)) (.inr (.inr x')) h))

theorem res_ne_row (g : Finset (Fin k)) (c : Part k) (i : Fin (𝓡.prec + 4)) (x : RowBit L k o) :
    pl.res g c i ≠ pl.row x := fun h => Sum.inl_ne_inr (@pl.injective (.inl (g, c, i)) (.inr (.inl x)) h)

end QueryPlaces

/-- The number of gates for a row. -/
def rowCost (𝓡 : Rules L R k b p Λ η) : ℕ := 2 * 4 ^ k * 𝓡.cost

theorem card_part (k : ℕ) : Fintype.card (Part k) = 2 * 4 ^ k := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_bool,
    show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  ring

/-- The number of bits of a row. -/
def rowBitsCard (L k o : ℕ) : ℕ := k + 2 * L.size + k * (2 * o)

theorem card_rowBit (L k o : ℕ) : Fintype.card (RowBit L k o) = rowBitsCard L k o := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, rowBitsCard]
  ring

/-- The number of instructions for a row, in the interpreter. -/
def rowSize (𝓡 : Rules L R k b p Λ η) : ℕ := 𝓡.rowCost + 2 * (2 * 4 ^ k * (𝓡.prec + 4)) + 2

/-- **The program for a query.** There are a routine `r`, which contains the tables for all possible
positions of the sites, and a program `Q` that uses it. From every memory that holds the data of a run and
the tables, the program leads to memories in which the result is close to the mean of the observable. The
input and the label do not change. -/
theorem exists_query (h : 𝓡.Below lay label N₀) (hN₀ : N₀ ≤ N) (hη : η ≤ 1) {o : ℕ} (ho : 2 * 𝓡.D < 2 ^ o)
    (pl : QueryPlaces 𝓡 o N₀ N) {W : ℕ} (hW : 2 * L + 𝓡.D < 2 ^ W) (hW' : k * L < 2 ^ W) (hk : k < 2 ^ W)
    (hε : 64 * 8 ^ k * 𝓡.eps ≤ 1) {N₁ B w : ℕ} (hN₁ : N + 𝓡.rowSize ≤ N₁) (hw : N₁ ≤ 2 ^ w) (hB : N₁ ≤ B) :
    ∃ (r : Routine B) (Q : Program),
      r.init.cost ≤ 𝓡.rowSize * (w + 3) ^ 2 * 2 ^ rowBitsCard L k o ∧
      Q.cost ≤ 2 ^ k * (2 * k * (45 * W ^ 2) + 2 * rowBitsCard L k o + 2 +
        (𝓡.rowSize * (8 * (w + 3) ^ 2 * (rowBitsCard L k o + 1)) + 2 * rowBitsCard L k o + 2)) +
        (finalCost k (𝓡.outDigits + W + 2 * k + 4) + 2 * (𝓡.outDigits + 2 * k + 3) + 2) ∧
      ∀ v : Admissible lay, v.m ∈ r.ok → ∀ t ∈ (Q.law v.m).support,
        t ∈ r.ok ∧ (∀ a < N₀, t a = v.m a) ∧ (∀ a, N₁ ≤ a → a < B → t a = v.m a) ∧
          |t.fixed 𝓡.outDigits (List.ofFn pl.out) - (𝓡.meanOf label v (observable v.x v.A)).re| ≤
            64 * 8 ^ k * 𝓡.eps := by
  classical
  -- the rows
  choose n hn1 hn2 hn3 using fun φ : RowBit L k o → Bool => exists_row (𝓡 := 𝓡) h hη φ
  let F : (RowBit L k o → Bool) → Mem → Part k × Fin (𝓡.prec + 4) → Bool :=
      fun φ m q => (n φ q.1 m).testBit q.2
  have hF (φ) : HasSize (Source.mem N) 𝓡.rowCost (F φ) := by
    have h1 := HasSize.pi (S := Source.mem N) (J := Part k) (κ := Fin (𝓡.prec + 4))
      (F := fun c m i => (n φ c m).testBit i) (s := fun _ => 𝓡.cost) fun c =>
        ((hn1 φ c).mono_source (Source.memOf_mono id hN₀)).wire fun i : Fin (𝓡.prec + 4) => (i : ℕ)
    refine h1.mono (le_of_eq ?_)
    rw [sum_const, card_univ, card_part, smul_eq_mul, rowCost]
  have hsize : selectSize (Part k × Fin (𝓡.prec + 4)) 0 𝓡.rowCost = 𝓡.rowSize := by
    rw [selectSize, rowSize, Fintype.card_prod, card_part, Fintype.card_fin, Nat.zero_add]
  have hNB : N ≤ B := by omega
  obtain ⟨r, hr1, hr2, hr3⟩ := exists_select_bits hF (out := fun φ q => pl.res (rowSet φ) q.1 q.2)
    (fun φ q q' hq => Prod.ext (pl.res_inj hq).2.1 (pl.res_inj hq).2.2) (fun φ q => pl.res_lt _ _ _) (N₁ :=
        N₁) (by
      rw [Fintype.card_prod, card_part, Fintype.card_fin]
      rw [rowSize] at hN₁
      omega) hw hB (ra := pl.row) fun x => (pl.row_lt x).trans_le hNB
  rw [hsize, card_rowBit] at hr1 hr2
  have hNtop : N ≤ r.top := hNB.trans r.le_top
  -- the program that writes a row
  let G := {g : Finset (Fin k) // g.Nonempty}
  have hrow (g : G) : ∃ P : Program, P.cost ≤ 2 * k * (45 * W ^ 2) + 2 * rowBitsCard L k o + 2 ∧
      ∀ (v : Admissible lay) (m : Mem), (∀ a < N₀, m a = v.m a) → ∃ m', P.law m = PMF.pure m' ∧
        (∀ x, m' (pl.row x) = rowBits o 𝓡.D g.1 g.2.choose v.x x) ∧
        ∀ a < r.top, (∀ x, a ≠ pl.row x) → m' a = m a := by
    have h1 := (size_rowBits (o := o) (x := fun v : Admissible lay => v.x) h.size_coord hW g.1
        g.2.choose).exists_program
      pl.row_injective (N' := r.top) (hN₀.trans hNtop) fun x => (pl.row_lt x).trans_le hNtop
    rwa [card_rowBit] at h1
  choose Wp hWp1 hWp2 using hrow
  -- the last step
  obtain ⟨Ff, hFin1, hFin2, hFin3⟩ := exists_final h hN₀ pl.res_lt hW hW' hk hε
  obtain ⟨Pf, hPf1, hPf2⟩ := (hFin1.wire fun i : Fin (𝓡.outDigits + 2 * k + 3) => (i : ℕ)).exists_program
    pl.out_injective (N' := r.top) hNtop fun i => (pl.out_lt i).trans_le hNtop
  rw [Fintype.card_fin] at hPf1
  let T := Fintype.card G
  let e : G ≃ Fin T := Fintype.equivFin G
  have hT : T ≤ 2 ^ k := by
    calc T ≤ Fintype.card (Finset (Fin k)) := Fintype.card_subtype_le _
      _ = 2 ^ k := by rw [Fintype.card_finset, Fintype.card_fin]
  let step : ℕ → Program := fun t => if ht : t < T then Wp (e.symm ⟨t, ht⟩) ++ r.run else []
  have hstep (g : G) : step (e g) = Wp g ++ r.run := by
    have h1 : step (e g) = Wp (e.symm ⟨e g, (e g).isLt⟩) ++ r.run := dif_pos (e g).isLt
    rw [h1, Fin.eta, Equiv.symm_apply_apply]
  refine ⟨r, seq step T ++ Pf, hr1, ?_, fun v hv t ht => ?_⟩
  · -- the number of bit operations
    rw [cost_append, cost_seq]
    refine Nat.add_le_add ?_ hPf1
    refine (sum_le_card_nsmul _ _ (2 * k * (45 * W ^ 2) + 2 * rowBitsCard L k o + 2 +
      (𝓡.rowSize * (8 * (w + 3) ^ 2 * (rowBitsCard L k o + 1)) + 2 * rowBitsCard L k o + 2)) fun j hj =>
      ?_).trans ?_
    · obtain ⟨g, rfl⟩ : ∃ g, j = e g := ⟨e.symm ⟨j, mem_range.mp hj⟩, by simp⟩
      rw [hstep, cost_append]
      exact Nat.add_le_add (hWp1 g) hr2
    · rw [card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hT
  -- the memories after `t` rounds
  let I : ℕ → Set Mem := fun t => {m | m ∈ r.ok ∧ (∀ a < N₀, m a = v.m a) ∧
      (∀ a, N₁ ≤ a → a < B → m a = v.m a) ∧
    ∀ g : G, (e g : ℕ) < t → Cluster.Is (Cluster.near 𝓡.D v.x) g.1 → ∀ c : Part k,
      |m.fixed 𝓡.prec (List.ofFn (pl.res g.1 c)) - cpart c.2.2 (𝓡.meanOn label v g.1 c.1 c.2.1)| ≤ 𝓡.eps}
  have hloop : (seq step T).Leads (I 0) (I T) := by
    refine Leads.seq T fun j hj m hm t ht => ?_
    obtain ⟨g, rfl⟩ : ∃ g, j = e g := ⟨e.symm ⟨j, hj⟩, by simp⟩
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hm
    obtain ⟨m', h1, h2, h3⟩ := hWp2 g v m hm2
    rw [hstep, law_append, h1, PMF.pure_bind] at ht
    -- the memory with the new row
    have hrow_ne {a : ℕ} (ha : a < N₀ ∨ N ≤ a) (x) : a ≠ pl.row x := fun e => by
      have := pl.row_ge x
      have := pl.row_lt x
      omega
    have hm'0 : ∀ a < N₀, m' a = v.m a := fun a ha =>
        (h3 a (ha.trans_le (hN₀.trans hNtop)) (hrow_ne (Or.inl ha))).trans
      (hm2 a ha)
    have hm'1 : m' ∈ r.ok := r.ok_congr m hm1 m' fun a ha ha' => h3 a ha' (hrow_ne (Or.inr (hNB.trans ha)))
    obtain ⟨h4, h5, h6⟩ := hr3 m' hm'1 t ht
    set φ : RowBit L k o → Bool := fun x => m' (pl.row x) with hφ
    have hφ' : φ = rowBits o 𝓡.D g.1 g.2.choose v.x := funext h2
    have hset : rowSet φ = g.1 := by rw [hφ', rowSet_rowBits]
    simp only [hset] at h4 h5
    have hres_ne {a : ℕ} (ha : a < N₀) (q : Part k × Fin (𝓡.prec + 4)) : a ≠ pl.res g.1 q.1 q.2 := fun e => by
      have := pl.res_ge g.1 q.1 q.2
      omega
    refine ⟨r.run_mem m' hm'1 t ht, fun a ha => (h5 a (ha.trans_le hN₀) (hres_ne ha)).trans (hm'0 a ha),
      fun a ha ha' => ?_, fun g' hg' hcl c => ?_⟩
    · rw [h6 a ha ha', h3 a (ha'.trans_le r.le_top) (hrow_ne (Or.inr (by omega)))]
      exact hm3 a ha ha'
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hlt | heq
      · -- the other sets
        have hne : g'.1 ≠ g.1 := fun h7 => by
          rw [Subtype.ext h7] at hlt
          exact lt_irrefl _ hlt
        have h7 : t.fixed 𝓡.prec (List.ofFn (pl.res g'.1 c)) = m.fixed 𝓡.prec (List.ofFn (pl.res g'.1 c)) :=
          Mem.fixed_congr _ fun a ha => by
            obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
            rw [h5 _ (pl.res_lt _ _ _) fun q h8 => hne (pl.res_inj h8).1,
              h3 _ ((pl.res_lt _ _ _).trans_le hNtop) (pl.res_ne_row _ _ _)]
        rw [h7]
        exact hm4 g' hlt hcl c
      · -- the new set
        have h7 : g' = g := e.injective (Fin.ext heq)
        subst h7
        have hsite : ∀ i ∈ g'.1, rowSite 𝓡.D φ i = v.x i := fun i hi => by
          rw [hφ']
          exact rowSite_rowBits ho g'.1 g'.2.choose v.x (hcl.dist_le hi g'.2.choose_spec)
        have h8 := hn3 φ (by
          rw [hset]
          intro y hy z hz
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
          rw [hsite i hi, hsite j hj]
          exact hcl.dist_le hi hj) (withMem h v m' hm'0) c
        rw [meanOf_withMem, hset, unitOn_congr hsite v.inj] at h8
        have h9 : t.nat (List.ofFn (pl.res g'.1 c)) = n φ c m' :=
          Mem.nat_ofFn (fun i => h4 (c, i)) (hn2 φ c m')
        rw [Mem.fixed, List.length_ofFn, h9]
        exact h8
  -- the end of the loop
  rw [law_append] at ht
  obtain ⟨m, hm, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hloop v.m ⟨hv, fun _ _ => rfl, fun _ _ _ => rfl, fun g hg =>
      absurd hg (Nat.not_lt_zero _)⟩
    m hm
  let ev : Evaluated 𝓡 lay label pl.res := ⟨withMem h v m hm2, fun g hg c => by
    have h1 := hm4 ⟨g, hg.nonempty⟩ (e _).isLt hg c
    rw [meanOn, meanOf_withMem]
    exact h1⟩
  obtain ⟨m', h1, h2, h3⟩ := hPf2 ev m fun _ _ => rfl
  rw [h1, PMF.mem_support_pure_iff] at ht
  subst ht
  have hout_ne {a : ℕ} (ha : a < N₀ ∨ N ≤ a) (x) : a ≠ pl.out x := fun e => by
    have := pl.out_ge x
    have := pl.out_lt x
    omega
  refine ⟨r.ok_congr m hm1 _ fun a ha ha' => h3 a ha' (hout_ne (Or.inr (hNB.trans ha))), fun a ha =>
      ?_, fun a ha ha' => ?_,
    ?_⟩
  · rw [h3 a (ha.trans_le (hN₀.trans hNtop)) (hout_ne (Or.inl ha))]
    exact hm2 a ha
  · rw [h3 a (ha'.trans_le r.le_top) (hout_ne (Or.inr (by omega)))]
    exact hm3 a ha ha'
  · have h4 : t.nat (List.ofFn pl.out) = Ff ev := Mem.nat_ofFn h2 (hFin2 ev)
    have h5 := hFin3 ev
    rw [meanOf_withMem] at h5
    rw [Mem.fixed, List.length_ofFn, h4]
    exact h5

end Rules

end LocalExpectations
