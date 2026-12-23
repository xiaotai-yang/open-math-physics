import GibbsDepth.GateInterpreter
import GibbsDepth.ExecCells

/-!
# Digitized processors (for the region executor)

The processor of a site `x` (`PathSum.Small`, field `op`) is a free circuit of depth `T` on the sites of the
ball of
radius `S` about `x` in `Q`, the digits of the record and `S` blanks. Here it is written as a list of exactly
`gateCount T b S` two-spin gates on its wires `ProcW Q x b S` (two extra blanks for the global phase and for
padding), `exists_procGates`. The gates are stored as a table for the interpreter: the wires relative to the
site
(`PWire b S`, through `procEmb`), the index of the gate in a net (`procEntry`), and the phases of the net
expansion (`procPhase`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

namespace Exec

namespace RegionExecutorDigit
variable {q : ℕ} [NeZero q]

/-- A unitary on at most two spins is a gate on two wires. -/
theorem gate_to_wire {W : Type*} [Fintype W] [DecidableEq W] {G : Op W q} (hG : G ∈ unitary (Op W q))
    {Z : Finset W} (hZ : #Z ≤ 2) (hne : Z.Nonempty) (hs : SupportedOn Z G) {d : W} (hd : d ∉ Z) :
    ∃ a c : W, ∃ g : Op (Fin 2) q, a ≠ c ∧ g ∈ unitary (Op (Fin 2) q) ∧ G = wireGate a c g := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hac, hZc⟩ : ∃ c, a ≠ c ∧ Z ⊆ {a, c} := by
    by_cases h : ∃ c ∈ Z, c ≠ a
    · obtain ⟨c, hc, hca⟩ := h
      refine ⟨c, Ne.symm hca, fun y hy => ?_⟩
      by_contra hy'
      simp only [mem_insert, mem_singleton, not_or] at hy'
      have : 2 < #Z := Finset.two_lt_card_iff.mpr
        ⟨a, c, y, ha, hc, hy, Ne.symm hca, Ne.symm hy'.1, Ne.symm hy'.2⟩
      omega
    · push_neg at h
      refine ⟨d, fun had => hd (had ▸ ha), fun y hy => ?_⟩
      rw [h y hy]; exact mem_insert_self _ _
  have hs' : SupportedOn ((univ : Finset (Fin 2)).map (LabelCut.pair a c hac)) G := by
    rw [LabelCut.range_pair]; exact hs.mono hZc
  obtain ⟨g, -, hg⟩ := exists_extendOp _ hs'
  refine ⟨a, c, g, hac, (extendOp_mem_unitary_iff _).mp (hg ▸ hG), ?_⟩
  rw [wireGate, dif_neg hac, hg]

/-- The gates of one layer as gates on two wires, with a global phase. -/
theorem layer_wires {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] (ε : Y ↪ W)
    {d : W} (hd : ∀ y, ε y ≠ d) {G : Op Y q} (hG : FreeLayerOn (univ : Finset Y) G) :
    ∃ (z : ℂ) (l : List (W × W × Op (Fin 2) q)), ‖z‖ = 1 ∧ l.length ≤ Fintype.card Y ∧
      (∀ t ∈ l, t.1 ≠ t.2.1 ∧ t.2.2 ∈ unitary (Op (Fin 2) q)) ∧
      extendOp ε G = z • (l.map fun t => wireGate t.1 t.2.1 t.2.2).prod := by
  classical
  obtain ⟨z, gates, hz, hlen, -, hg, rfl⟩ := hG.exists_gates
  have hconv : ∀ t ∈ gates, ∃ t' : W × W × Op (Fin 2) q,
      (t'.1 ≠ t'.2.1 ∧ t'.2.2 ∈ unitary (Op (Fin 2) q)) ∧ extendOp ε t.2 = wireGate t'.1 t'.2.1 t'.2.2 := by
    intro t ht
    obtain ⟨hne, -, hcard, hs, hu⟩ := hg t ht
    obtain ⟨a, c, g, hac, hgu, e⟩ := gate_to_wire (extendOp_unitary ε hu) (Z := t.1.map ε)
      (by rw [card_map]; exact hcard) (Finset.map_nonempty.mpr hne) (supportedOn_extendOp ε hs) (d := d)
      (by simp only [mem_map, not_exists, not_and]; exact fun y _ => hd y)
    exact ⟨(a, c, g), ⟨hac, hgu⟩, e⟩
  haveI : Nonempty (W × W × Op (Fin 2) q) := ⟨(d, d, 1)⟩
  choose! f hf using hconv
  refine ⟨z, gates.map f, hz, by rw [List.length_map]; exact hlen.trans (by simp), fun t ht => ?_, ?_⟩
  · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
    exact (hf t0 ht0).1
  · rw [map_smul, map_list_prod, List.map_map, List.map_map]
    congr 1
    exact congrArg List.prod (List.map_congr_left fun t ht => (hf t ht).2)

/-- The gates of a free circuit as gates on two wires, with a global phase. -/
theorem circuit_wires {Y W : Type*} [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] (ε : Y ↪ W)
    {d : W} (hd : ∀ y, ε y ≠ d) {T : ℕ} {U : Op Y q} (hU : FreeDepth T U) :
    ∃ (z : ℂ) (l : List (W × W × Op (Fin 2) q)), ‖z‖ = 1 ∧ l.length ≤ T * Fintype.card Y ∧
      (∀ t ∈ l, t.1 ≠ t.2.1 ∧ t.2.2 ∈ unitary (Op (Fin 2) q)) ∧
      extendOp ε U = z • (l.map fun t => wireGate t.1 t.2.1 t.2.2).prod := by
  obtain ⟨layers, hlen, hL, rfl⟩ := hU
  induction layers generalizing T with
  | nil => exact ⟨1, [], norm_one, by simp, by simp, by simp⟩
  | cons G layers ih =>
    obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by simp at hlen; omega⟩
    obtain ⟨z₁, l₁, hz₁, hl₁, ht₁, e₁⟩ := layer_wires ε hd (hL G (by simp))
    obtain ⟨z₂, l₂, hz₂, hl₂, ht₂, e₂⟩ := ih (T := T') (by simp at hlen; omega)
      (fun W' hW' => hL W' (by simp [hW']))
    refine ⟨z₁ * z₂, l₁ ++ l₂, by rw [norm_mul, hz₁, hz₂, one_mul], ?_, ?_, ?_⟩
    · rw [List.length_append]; nlinarith
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      exacts [ht₁ t h, ht₂ t h]
    · rw [List.prod_cons, map_mul, e₁, e₂, List.map_append, List.prod_append, smul_mul_smul_comm]

/-- The window has at least as many places as a ball has sites. -/
theorem relPos_val_le {L : ℕ} [NeZero L] {S : ℕ} {a c : ZMod L} (h : cyc (a - c) ≤ S) :
    (c - a + (S : ZMod L)).val ≤ 2 * S := by
  have h1 : ((a - c).valMinAbs).natAbs ≤ S := h
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, n ≤ 2 * S ∧ (n : ZMod L) = c - a + S := by
    refine ⟨((S : ℤ) - (a - c).valMinAbs).toNat, by omega, ?_⟩
    have e : ((((S : ℤ) - (a - c).valMinAbs).toNat : ℕ) : ℤ) = (S : ℤ) - (a - c).valMinAbs :=
      Int.toNat_of_nonneg (by omega)
    have e2 := congrArg (fun k : ℤ => (k : ZMod L)) e
    simp only [Int.cast_natCast, Int.cast_sub, ZMod.coe_valMinAbs] at e2
    rw [e2]; ring
  rw [← hn', ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans hn

end RegionExecutorDigit

open RegionExecutorDigit

section Digit
variable {L q b T S : ℕ} [NeZero L] [NeZero q]

/-- The wires of the processor of the site `x`: the sites of its ball in `Q`, the digits of the record, the
blanks
of the processor and two extra blanks. -/
abbrev ProcW (Q : Finset (Site L)) (x : Site L) (b S : ℕ) :=
  ((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ (Fin S ⊕ Fin 2)

/-- The wires of a processor relative to its site: the window, the digits of the record, the blanks of the
processor and two extra blanks. -/
abbrev PWire (b S : ℕ) := (Win S ⊕ Fin b) ⊕ (Fin S ⊕ Fin 2)

/-- The number of gates of a digitized processor: one gate for the global phase, and at most one gate for
every
wire and every layer. -/
def gateCount (T b S : ℕ) : ℕ := T * (winCard S + b + S + 2) + 1

/-- The digits of the record are loaded, the blanks are blank: the sites of the ball as a part of the wires.
-/
def loadIn (Q : Finset (Site L)) (x : Site L) (S : ℕ) (w : Word (Fin b) q) :
    Matrix (Word (ProcW Q x b S) q) (Word (nbhd {x} S ∩ Q : Finset (Site L)) q) ℂ :=
  addWord (Function.Embedding.inl.trans Function.Embedding.inl) (Sum.elim (Sum.elim 0 w) 0)

/-- The position of the site `y` in the window about the site `x`. -/
def relPos (S : ℕ) (x y : Site L) : Win S :=
  (⟨min (y.1 - x.1 + (S : ZMod L)).val (2 * S), by omega⟩,
    ⟨min (y.2 - x.2 + (S : ZMod L)).val (2 * S), by omega⟩)

/-- Different sites of a ball have different positions in the window. -/
theorem relPos_injOn (x : Site L) : Set.InjOn (relPos S x) (nbhd {x} S : Set (Site L)) := by
  intro y hy y' hy' h
  have hd := mem_nbhd_singleton.mp (Finset.mem_coe.mp hy)
  have hd' := mem_nbhd_singleton.mp (Finset.mem_coe.mp hy')
  unfold Site.dist at hd hd'
  have h1 := congrArg (fun p => ((p.1 : Fin (2 * S + 1)) : ℕ)) h
  have h2 := congrArg (fun p => ((p.2 : Fin (2 * S + 1)) : ℕ)) h
  simp only [relPos] at h1 h2
  rw [min_eq_left (relPos_val_le (by omega)), min_eq_left (relPos_val_le (by omega))] at h1 h2
  have e1 := ZMod.val_injective L h1
  have e2 := ZMod.val_injective L h2
  exact Prod.ext (by linear_combination e1) (by linear_combination e2)

/-- **The processors as lists of gates.** The processor of the site `x` is the circuit `runGates u v g` of
`gateCount T b S` two-spin gates. Its matrix element between the loaded record `w` and blanks is the operator
`A w` of the record on the ball. -/
theorem exists_procGates {X : PathSum (Rec b q) (Site L) q} {Q : Finset (Site L)}
    {loc : Word (Fin b) q → Site L} (hX : X.Small T S Q loc) (x : Site L) :
    ∃ (u v : Fin (gateCount T b S) → ProcW Q x b S) (g : Fin (gateCount T b S) → Op (Fin 2) q)
      (A : Word (Fin b) q → Op (nbhd {x} S ∩ Q : Finset (Site L)) q),
      (∀ i, u i ≠ v i) ∧ (∀ i, g i ∈ unitary (Op (Fin 2) q)) ∧
      (∀ w, loc w = x → X.op (toLex w) = embed _ (A w)) ∧
      ∀ w, (loadIn Q x S w)ᴴ * runGates u v g * loadIn Q x S w = A w := by
  classical
  obtain ⟨A, hB, hA⟩ := hX.op x
  obtain ⟨-, U, hU, hUA⟩ := hB
  let ε : (((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ Fin S) ↪ ProcW Q x b S :=
    (Function.Embedding.refl _).sumMap Function.Embedding.inl
  let d₀ : ProcW Q x b S := .inr (.inr 0)
  let d₁ : ProcW Q x b S := .inr (.inr 1)
  have hd₀ : ∀ y, ε y ≠ d₀ := fun y h => by rcases y with y | y <;> simp [ε, d₀] at h
  have hd : d₀ ≠ d₁ := by simp [d₀, d₁]
  obtain ⟨z, l, hz, hl, ht, e⟩ := circuit_wires ε hd₀ hU
  -- the number of wires of the processor
  have hball : #(nbhd {x} S ∩ Q) ≤ winCard S := by
    have h1 : Set.InjOn (relPos S x) ((nbhd {x} S ∩ Q : Finset (Site L)) : Set (Site L)) :=
      (relPos_injOn x).mono fun y hy => (mem_inter.mp (Finset.mem_coe.mp hy)).1
    have h2 := Finset.card_le_card_of_injOn (relPos S x) (t := (univ : Finset (Win S)))
      (fun _ _ => Finset.mem_coe.mpr (mem_univ _)) h1
    simpa [winCard, Fintype.card_prod, Fintype.card_fin, sq] using h2
  have hcard : Fintype.card (((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ Fin S) ≤ winCard S + b + S := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  set n := gateCount T b S with hn
  have hln : l.length + 1 ≤ n := by
    have := Nat.mul_le_mul_left T hcard
    have h3 : T * (winCard S + b + S) ≤ T * (winCard S + b + S + 2) := Nat.mul_le_mul_left T (by omega)
    rw [hn, gateCount]; omega
  -- the padded list of gates
  let l' : List (ProcW Q x b S × ProcW Q x b S × Op (Fin 2) q) :=
    l ++ List.replicate (n - 1 - l.length) (d₀, d₁, 1) ++ [(d₀, d₁, z • 1)]
  have hl' : l'.length = n := by simp [l']; omega
  have hwg (g' : Op (Fin 2) q) : wireGate d₀ d₁ g' = extendOp (LabelCut.pair d₀ d₁ hd) g' := by
    rw [wireGate, dif_neg hd]
  have hprod : (l'.map fun t => wireGate t.1 t.2.1 t.2.2).prod = extendOp ε U := by
    rw [e]
    simp only [l', List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hwg, map_one, one_pow, map_smul]
    rw [Matrix.mul_smul, mul_one]
  -- every gate of the padded list
  have hmem : ∀ t ∈ l', t.1 ≠ t.2.1 ∧ t.2.2 ∈ unitary (Op (Fin 2) q) := by
    intro t htl
    simp only [l', List.mem_append, List.mem_replicate, List.mem_singleton] at htl
    rcases htl with (h | ⟨-, rfl⟩) | rfl
    · exact ht t h
    · exact ⟨hd, one_mem _⟩
    · refine ⟨hd, ?_⟩
      have hzz : star z * z = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]; simp
      have hzz' : z * star z = 1 := by rw [mul_comm, hzz]
      rw [Unitary.mem_iff, star_smul, smul_mul_smul_comm, smul_mul_smul_comm, star_one, mul_one, hzz, hzz',
        one_smul]
      exact ⟨rfl, rfl⟩
  let get : Fin n → ProcW Q x b S × ProcW Q x b S × Op (Fin 2) q :=
    fun i => l'.get (Fin.cast hl'.symm (Fin.rev i))
  have hget (i : Fin n) : get i ∈ l' := List.get_mem _ _
  refine ⟨fun i => (get i).1, fun i => (get i).2.1, fun i => (get i).2.2, A, fun i => (hmem _ (hget i)).1,
    fun i => (hmem _ (hget i)).2, fun w hw => hA w hw, fun w => ?_⟩
  -- the circuit is the extension of the processor
  have hrun : runGates (fun i => (get i).1) (fun i => (get i).2.1) (fun i => (get i).2.2) = extendOp ε U := by
    rw [← hprod, runGates]
    congr 1
    apply List.ext_getElem (by simp [hl'])
    intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, Fin.rev_rev, get, List.get_eq_getElem, Fin.coe_cast]
  rw [hrun]
  -- the words
  have F1 (v : Word (nbhd {x} S ∩ Q : Finset (Site L)) q) (y : (nbhd {x} S ∩ Q : Finset (Site L))) :
      fillWord (Function.Embedding.inl.trans Function.Embedding.inl) (Sum.elim (Sum.elim 0 w) 0 :
        Word (ProcW Q x b S) q) v (Sum.inl (Sum.inl y)) = v y :=
    fillWord_apply (Function.Embedding.inl.trans Function.Embedding.inl) _ v y
  have F2 (v : Word (nbhd {x} S ∩ Q : Finset (Site L)) q) (k : Fin b) :
      fillWord (Function.Embedding.inl.trans Function.Embedding.inl) (Sum.elim (Sum.elim 0 w) 0 :
        Word (ProcW Q x b S) q) v (Sum.inl (Sum.inr k)) = w k :=
    fillWord_off _ _ _ fun z hz => by simp at hz
  have F3 (v : Word (nbhd {x} S ∩ Q : Finset (Site L)) q) (k : Fin S ⊕ Fin 2) :
      fillWord (Function.Embedding.inl.trans Function.Embedding.inl) (Sum.elim (Sum.elim 0 w) 0 :
        Word (ProcW Q x b S) q) v (Sum.inr k) = 0 :=
    fillWord_off _ _ _ fun z hz => by simp at hz
  have G1 (v : Word ((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) q) (y) :
      fillWord (Function.Embedding.inl : _ ↪ ((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ Fin S)
        (0 : Word (((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ Fin S) q) v (Sum.inl y) = v y :=
    fillWord_apply _ _ v y
  have G2 (v : Word ((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) q) (k : Fin S) :
      fillWord (Function.Embedding.inl : _ ↪ ((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ Fin S)
        (0 : Word (((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ Fin S) q) v (Sum.inr k) = 0 :=
    fillWord_off _ _ _ fun z hz => by simp at hz
  have hw (v : Word (nbhd {x} S ∩ Q : Finset (Site L)) q) :
      (fun y => fillWord (Function.Embedding.inl.trans Function.Embedding.inl) (Sum.elim (Sum.elim 0 w) 0 :
        Word (ProcW Q x b S) q) v (ε y)) =
      fillWord Function.Embedding.inl 0 (Sum.elim v w) := by
    funext y
    rcases y with (y | k) | k
    · exact (F1 v y).trans (G1 (Sum.elim v w) (Sum.inl y)).symm
    · exact (F2 v k).trans (G1 (Sum.elim v w) (Sum.inr k)).symm
    · exact (F3 v (Sum.inl k)).trans (G2 (Sum.elim v w) k).symm
  ext i j
  rw [loadIn, addWord_star_mul_mul, submatrix_apply, extendOp_apply, if_pos]
  · have h2 := congrFun (congrFun hUA (Sum.elim i w)) (Sum.elim j w)
    rw [blankIn, addWord_star_mul_mul, submatrix_apply, Matrix.smul_apply, choice_elim, if_pos rfl,
      Complex.ofReal_one, inv_one, one_smul] at h2
    rw [← h2, hw i, hw j]
  · intro y hy
    rcases y with y | y | y
    · exact absurd (mem_map_of_mem ε (mem_univ (Sum.inl y))) hy
    · exact absurd (mem_map_of_mem ε (mem_univ (Sum.inr y))) hy
    · rw [F3, F3]

/-- The wires of a processor as wires relative to its site. -/
def procEmb (Q : Finset (Site L)) (x : Site L) (b S : ℕ) : ProcW Q x b S ↪ PWire b S :=
  ((⟨fun y => relPos S x y, fun y y' h => Subtype.ext (relPos_injOn x
      (mem_inter.mp y.2).1 (mem_inter.mp y'.2).1 h)⟩ : (nbhd {x} S ∩ Q : Finset (Site L)) ↪ Win S).sumMap
    (Function.Embedding.refl _)).sumMap (Function.Embedding.refl _)

end Digit

/-! ### The tables -/

section Tables
variable {L q b T S : ℕ} [NeZero L] [NeZero q] {X : PathSum (Rec b q) (Site L) q} {Q : Finset (Site L)}
  {loc : Word (Fin b) q → Site L} {δ : ℝ}

/-- The gates of the processor of a site, with their wires (chosen once and for all). -/
def procGates (hX : X.Small T S Q loc) (x : Site L) :
    Fin (gateCount T b S) → ProcW Q x b S × ProcW Q x b S × Op (Fin 2) q :=
  fun i => ((exists_procGates hX x).choose i, (exists_procGates hX x).choose_spec.choose i,
    (exists_procGates hX x).choose_spec.choose_spec.choose i)

/-- The operator of a record on the ball of its site, as executed by the gates `procGates`. -/
def procOp (hX : X.Small T S Q loc) (x : Site L) : Word (Fin b) q → Op (nbhd {x} S ∩ Q : Finset (Site L)) q :=
  (exists_procGates hX x).choose_spec.choose_spec.choose_spec.choose

theorem procGates_ne (hX : X.Small T S Q loc) (x : Site L) (i : Fin (gateCount T b S)) :
    (procGates hX x i).1 ≠ (procGates hX x i).2.1 :=
  (exists_procGates hX x).choose_spec.choose_spec.choose_spec.choose_spec.1 i

theorem procGates_mem (hX : X.Small T S Q loc) (x : Site L) (i : Fin (gateCount T b S)) :
    (procGates hX x i).2.2 ∈ unitary (Op (Fin 2) q) :=
  (exists_procGates hX x).choose_spec.choose_spec.choose_spec.choose_spec.2.1 i

/-- The operator of a record is the operator of its site on the ball. -/
theorem op_eq_procOp (hX : X.Small T S Q loc) {w : Word (Fin b) q} {x : Site L} (hw : loc w = x) :
    X.op (toLex w) = embed _ (procOp hX x w) :=
  (exists_procGates hX x).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 w hw

/-- **The gates execute the operator**: the matrix element between the loaded record and blanks. -/
theorem procGates_load (hX : X.Small T S Q loc) (x : Site L) (w : Word (Fin b) q) :
    (loadIn Q x S w)ᴴ * runGates (fun i => (procGates hX x i).1) (fun i => (procGates hX x i).2.1)
      (fun i => (procGates hX x i).2.2) * loadIn Q x S w = procOp hX x w :=
  (exists_procGates hX x).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 w

/-- **The table of the interpreter**: the wires of a gate relative to the site, and the index of its gate in
the net. -/
def procEntry (hX : X.Small T S Q loc) (N : GateNet q δ) (x : Site L) (i : Fin (gateCount T b S)) :
    PWire b S × PWire b S × Fin N.size :=
  (procEmb Q x b S (procGates hX x i).1, procEmb Q x b S (procGates hX x i).2.1,
    N.idx (procGates hX x i).2.2)

/-- **The phases of the net expansion** of a gate: `1` for the net gate, the coefficient for a Weyl operator.
-/
def procPhase (hX : X.Small T S Q loc) (N : GateNet q δ) (x : Site L) (i : Fin (gateCount T b S)) :
    Choice q → ℂ
  | none => 1
  | some (l, s) => N.coef (procGates hX x i).2.2 l s

theorem norm_procPhase (hX : X.Small T S Q loc) (N : GateNet q δ) (x : Site L) (i : Fin (gateCount T b S))
    (o : Choice q) : ‖procPhase hX N x i o‖ = 1 := by
  cases o with
  | none => simp [procPhase]
  | some l => exact N.norm_coef _ _ _

end Tables

end Exec
end GibbsDepth
