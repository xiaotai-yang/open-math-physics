# CUT: label cut (E3), interpreter (E5), region executor (E4+E5)

STATUS (23 Dec, final hand-back): all files below compile with 0 sorry, axioms propext/Classical.choice/Quot.sound only,
lines ≤ 110, not imported by GibbsDepth.lean: LabelCut (699 l.), GateInterpreter (~540), RegionExecutorReuse (189),
RegionExecutorLoad (~285), RegionExecutorDigit (~335), RegionExecutorUnit (~335), RegionExecutorStep (~80),
RegionExecutorCells (~145). `Exec.RegionCircuitsPoly q` is NOT proved: see §3.3 for what remains.
TARGET (GEO's ExecCells.lean): `Exec.RegionCircuitsPoly q`.

## 1. LabelCut.lean (import GibbsDepth.Twirl, BlockRegisters)
```lean
abbrev Label (V q) := V → Fin q × Fin q                      -- shift, clock frequency at every spin
def weylPhase (w w' : Label V q) : Fin q := ∑ x, (w x).2 * (w' x).1
theorem weylAll_mul : weylAll w * weylAll w' = clockRoot q ^ (weylPhase w w' : ℕ) • weylAll (w + w')
def heisOp (x : Label V q × Fin q) := clockRoot q ^ (x.2 : ℕ) • weylAll x.1          -- Weyl op with a phase digit
def heisMul x y := (x.1 + y.1, x.2 + y.2 + weylPhase x.1 y.1)                       -- Heisenberg group (assoc.)
def heisProd (l : List _) := l.foldr heisMul (0, 0)
theorem heisProd_append : heisProd (l₁ ++ l₂) = heisMul (heisProd l₁) (heisProd l₂)  -- tree / scan
theorem list_prod_heisOp : (l.map heisOp).prod = heisOp (heisProd l)
theorem weylAll_eq_prod_cells (cell : V → ι) ... : weylAll w = (s.map fun c => weylAll (w restricted to cell c)).prod
def labelCoeff (A : Op V q) (w) : ℂ := (q ^ |V|)⁻¹ * trace ((weylAll w)ᴴ * A)
theorem sum_labelCoeff_smul : ∑ w, labelCoeff A w • weylAll w = A ;  norm_labelCoeff_le : ‖c_w(A)‖ ≤ ‖A‖
theorem labelCoeff_eq_bell : labelCoeff A w = star Φ ⬝ᵥ (extendOp inl ((weylAll w)ᴴ * A) *ᵥ Φ)
theorem list_prod_eq_sum_labels (W : Fin m → Op V q) :
  (List.ofFn W).prod = ∑ P : Fin m → Label V q, (∏ i, labelCoeff (W i) (P i)) • heisOp (heisProd (List.ofFn fun i => (P i, 0)))
def toLabel (x : Word (V ⊕ V) q) : Label V q          -- label register: 2 digits per spin
theorem HasBlock.weylFamily : HasBlock 2 0 1 (choice fun x => weylAll (toLabel x))
theorem HasBlock.heisFamily : HasBlock 3 0 1 (choice fun x : Word ((V ⊕ V) ⊕ Unit) q => heisOp (...))
theorem HasFamily.labelCoeff (h : HasFamily d w α 0 A) :            -- A : Word K q → Op V q, the numbers on private spins
  HasFamily (d + 6) (2 |V| + w) α 0 fun x : Word (K ⊕ (V ⊕ V)) q => labelCoeff (A κ(x)) (toLabel P(x)) • (1 : Op X q)
theorem HasFamily.label_cut (h : HasFamily d w α 0 A) : HasFamily (d + 10) (4 |V| + w) (q ^ (2|V|) * α) 0 A
theorem HasFamily.prod_label_cut (h : ∀ i, HasFamily d w α 0 (A i)) (hW : family of heisOp (heisProd of m labels), depth dW) :
  HasFamily (d + dW + 8) (m (4|V| + w) + wW) (q ^ (2 m |V|) * α ^ m) 0 fun x : Word (Fin m × K) q => (List.ofFn fun i => A i (x i)).prod
theorem HasBlock.heisProd_seq m : that family with dW = 2 m (data part applied one by one; classical tree version: with CLS)
```
## 2. GateInterpreter.lean
```lean
structure GateNet (q) (δ) where size; gate : Fin size → Op (Fin 2) q (unitary); idx; coef (‖·‖ ≤ 1);
  decomp : ∀ g ∈ unitary, g = gate (idx g) + δ • ∑ l, coef g l • weylAll l
theorem exists_gateNet q : ∃ C K, ∀ δ ∈ (0,1], ∃ N : GateNet q δ, N.size ≤ (C / δ) ^ K
def runDesc (G : ι → Op (Fin 2) q) (e : Fin s → Option (W × W × ι)) : Op W q      -- entry 0 acts first
theorem exists_interpreter (G) (hG unitary) (dec : Word E q → Option (W × W × ι)) s :
  HasBlock (s * (|W|^2 * |ι| * 3 synthDepth q (|E| + 2))) 0 1 (choice fun x : Word (Fin s × E) q => runDesc G (dec ∘ entries x))
def runGates (u v : Fin s → W) (g : Fin s → Op (Fin 2) q) : Op W q
theorem GateNet.runGates_eq_sum : runGates u v g = ∑ l : Fin s → Option Label, (∏ i, N.weight (g i) (l i)) • runGates u v (N.choose (g i) (l i))
theorem GateNet.sum_weight_le : ∑ l, ∏ i, ‖N.weight (g i) (l i)‖ ≤ (1 + q^4 δ)^s
def digitVal (x : Word (Fin K) q) : ℕ   -- base q, least significant first
theorem HasBlock.pow_digits (|r| ≤ 1) K : HasBlock (K * synthDepth q 2) K 1 (choice fun x => r ^ digitVal x • 1)
theorem prod_eq_prod_pow_count : ∏ i, a (κ i) = ∏ γ, a γ ^ #{i | κ i = γ}
```
## 3. Region executor (target `Exec.RegionCircuitsPoly q`, GEO's ExecCells.lean, costBase version)

### 3.1 Design (agreed with GEO, CLS; constants changed by GEO: chunk D = 32 D², cutExp D = 2 (2D)²)
Budget: depth C (D + Y)^K, blanks C (h² + m + 1) Y^K, Y = costBase. So NOTHING per data site and no D² per cell; D² only
per station (≤ m/(8D²) stations, compacted from the chunk starts).
* G ρ = product over τ₀ < shifts S of blocks "if tr κ = τ₀ then G_τ₀ κ else 1"; G_τ₀ has fixed cells.
* UNIT = register + decoder (square position (2D × 2D) ↦ wire). In-place unit of a cell: register = its data sites (fixed for τ₀).
  Station: register = a 2D × 2D square (dummies outside the cell) ⊕ partner square (Φ). Crossing station (per slot): the window.
* STEP t < chunk: every unit applies its t-th item. Processor items: description = CLS table (procEntry) at the item's site,
  wires converted to square positions; PRIVATE choices per unit and gate (law 1 : δ/2 per Weyl choice), phases procPhase by
  CLS's phaseDepth_uses, record loaded (HasBlock.of_loaded), interpreter (exists_interpreter), LCU average INSIDE the step block
  (key_average), so the step block is exact: θ = (1 + q⁴δ)^(-gateCount) per processor item. Crossing Weyl parts: interpreter
  entries with Weyl instructions (no choices). Separators: in place the fixed cellProj block (of_letterProj), at stations the
  masked projector (mask per position from a table, station-size register).
* LOOP over t: HasBlock.list_prod_reuse_par (quantum work tested in blocks, work × (1 + log chunk)); classical step data as DATA
  (HasBlock.pullback_data, pullbackOp_mul_addWord), compressed at the end.
* STATIONS: labelCoeff of the chunk product with a private uniform label on the square (HasFamily.labelCoeff): factor
  q^(-cutExp D) per cut chunk. Data cell: Weyl of the product of its stations' labels, position by position (CLS: entries_prod
  with the one-site Heisenberg monoid), phase digit accumulated.
* NUMBERS: θ per record of the region (every processor runs once through the interpreter), crossing coefficients at crossing
  stations (key labels), (0,0): CLS hasBlock_start (valid · coef · q^(-padExp)).

### 3.2 Proved files (not imported by GibbsDepth.lean)
GibbsDepth/RegionExecutorReuse.lean (0 sorry):
```lean
theorem HasBlock.mul_reuse_with (h₁ : HasBlock d₁ w α₁ A₁) (h₂ : HasBlock d₂ w α₂ A₂)
    (hP : HasBlock dP wP 1 (letterProj (univ.map (inl : V ↪ V ⊕ Fin w))ᶜ (0 : Word (V ⊕ Fin w) q))) :
    HasBlock (d₁ + dP + d₂) (w + wP) (α₁ * α₂) (A₁ * A₂)
theorem HasBlock.letterProj_blocks (hq : 2 ≤ q) (nb w0 : ℕ) :
    HasBlock (2 * w0 ^ 2 + 2) nb 1 (letterProj (univ.map (inl : V ↪ V ⊕ Fin (nb * w0)))ᶜ (0 : Word (V ⊕ Fin (nb * w0)) q))
theorem HasBlock.list_prod_reuse_par (hq : 2 ≤ q) (nb w0 k : ℕ) (hl : l.length ≤ 2 ^ k)
    (h : ∀ i ∈ l, HasBlock (D i) (nb * w0) (β i) (B i)) :
    HasBlock ((l.map D).sum + (2 ^ k - 1) * (2 * (w0 + k) ^ 2 + 2)) (nb * (w0 + k)) (l.map β).prod (l.map B).prod
```
GibbsDepth/RegionExecutorLoad.lean (0 sorry):
```lean
theorem HasBlock.of_loaded {M : Op ((V ⊕ Bc) ⊕ Fin w) q} (hM : FreeDepth d M) {G : Word Bc q → Op V q} (hα : 0 < α)
    (h : ∀ o i j, M (Sum.elim (Sum.elim i o) 0) (Sum.elim (Sum.elim j o) 0) = (α : ℂ)⁻¹ * G o i j) :
    HasBlock (d + 2) (Fintype.card Bc + w) α (choice G)          -- M reads a load register Bc (copy of the out register)
def pullbackOp (σ : Equiv.Perm (Word (K ⊕ (O ⊕ Fin c)) q)) (A : Op (V ⊕ O) q) : Op (V ⊕ (K ⊕ (O ⊕ Fin c))) q
theorem HasBlock.pullback_data (hG : HasBlock d w α (choice G')) (hσ : FreeDepth dσ (wordOp σ)) :
    HasBlock (dσ + d + dσ) w α (pullbackOp σ (choice G'))
theorem pullbackOp_mul_addWord (hF : ∀ κ y, σ (Sum.elim κ (Sum.elim y 0)) = Sum.elim κ (Sum.elim (y + F κ) 0)) :
    pullbackOp σ (choice G) * addWord (dataEmb V K O c) 0 = addWord (dataEmb V K O c) 0 * choice fun κ => G (F κ)
```
GibbsDepth/RegionExecutorDigit.lean (0 sorry): processors as gate lists and the TABLES for CLS.
```lean
abbrev ProcW Q x b S := ((nbhd {x} S ∩ Q : Finset (Site L)) ⊕ Fin b) ⊕ (Fin S ⊕ Fin 2)   -- wires of the processor of x
abbrev PWire b S := (Win S ⊕ Fin b) ⊕ (Fin S ⊕ Fin 2)                                    -- the same, relative to the site
def gateCount T b S := T * (winCard S + b + S + 2) + 1
def loadIn Q x S w := addWord (inl.trans inl) (Sum.elim (Sum.elim 0 w) 0)                 -- record loaded, blanks blank
theorem exists_procGates (hX : X.Small T S Q loc) (x) : ∃ (u v : Fin (gateCount T b S) → ProcW Q x b S) g A,
    (∀ i, u i ≠ v i) ∧ (∀ i, g i ∈ unitary _) ∧ (∀ w, loc w = x → X.op (toLex w) = embed _ (A w)) ∧
    ∀ w, (loadIn Q x S w)ᴴ * runGates u v g * loadIn Q x S w = A w
def relPos S x y : Win S        theorem relPos_injOn x : Set.InjOn (relPos S x) (nbhd {x} S)
def procEmb Q x b S : ProcW Q x b S ↪ PWire b S
def procGates hX x : Fin (gateCount T b S) → ProcW Q x b S × ProcW Q x b S × Op (Fin 2) q     -- chosen once
def procEntry hX (N : GateNet q δ) x i : PWire b S × PWire b S × Fin N.size                   -- TABLE for computes_table
def procPhase hX N x i : Choice q → ℂ     (none ↦ 1, some (l, s) ↦ N.coef (gate) l s);  norm_procPhase : ‖·‖ = 1
```
def procOp hX x : Word (Fin b) q → Op (nbhd {x} S ∩ Q) q;  op_eq_procOp (loc w = x) : X.op (toLex w) = embed _ (procOp hX x w)
theorem procGates_load : (loadIn Q x S w)ᴴ * runGates (procGates ·).1 (·).2.1 (·).2.2 * loadIn Q x S w = procOp hX x w
procGates_ne, procGates_mem
```
GibbsDepth/RegionExecutorUnit.lean (0 sorry): one unit = interpreter on R ⊕ (Fin b ⊕ Fin p) with a loaded record.
```lean
def choiceLaw q δ : Choice q → ℝ   (none ↦ 1, some ↦ δ/2);  sum_choiceLaw : Σ = 1 + q⁴ δ;  GateNet.phase N g : Choice q → ℂ
theorem GateNet.lcu_runGates : Σ_l (∏ choiceLaw (l i) / (1 + q⁴δ)) • ((∏ N.phase (g i) (l i)) • runGates u v (choose)) =
    ((1 + q⁴δ)^s)⁻¹ • runGates u v g
theorem runGates_extendOp ψ : runGates (ψ ∘ u) (ψ ∘ v) g = extendOp ψ (runGates u v g);  runDesc_some (rfl)
def unitLoad R p w := addWord inl (Sum.elim 0 (Sum.elim w 0));  def unitOp G dec x w := (unitLoad R p w)ᴴ * runDesc G (dec ∘ entries x) * unitLoad R p w
theorem unit_block G hG dec s : HasBlock (interpDepth q |R ⊕ (Fin b ⊕ Fin p)| |ι| s |E| + 2) (b + p) 1
    (choice fun o : Word ((Fin s × E) ⊕ Fin b) q => unitOp G dec (o ∘ inl) (o ∘ inr))
def Exec.instrGate N : Fin N.size ⊕ Label (Fin 2) q → Op (Fin 2) q;  def Exec.instr N g : Choice q → Fin N.size ⊕ Label (Fin 2) q
def Exec.procUnitEmb (ψ : (nbhd {x} S ∩ Q) ↪ R) : ProcW Q x b S ↪ R ⊕ (Fin b ⊕ Fin (S + 2))
theorem Exec.unitLoad_extendOp : (unitLoad R (S+2) w)ᴴ * extendOp (procUnitEmb ψ) M * unitLoad R (S+2) w = extendOp ψ ((loadIn Q x S w)ᴴ * M * loadIn Q x S w)
theorem Exec.unitOp_lcu_proc hX N x ψ dec desc
    (hdesc : ∀ l i, dec (desc l (i, ·)) = some (procUnitEmb ψ (procGates hX x i).1, procUnitEmb ψ (procGates hX x i).2.1, instr N (procGates hX x i).2.2 (l i))) w :
    Σ_l (∏ choiceLaw (l i)/(1+q⁴δ)) • ((∏ N.phase (gate i) (l i)) • unitOp (instrGate N) dec (desc l) w) = ((1+q⁴δ)^gateCount)⁻¹ • extendOp ψ (procOp hX x w)
```
GibbsDepth/RegionExecutorStep.lean (0 sorry): averages over private choices of many units.
```lean
theorem sum_units (p : Fin n → Word E q → ℂ) (M : Fin n → Word E q → R) :
    Σ_{l : Word (Fin n × E) q} (∏ u, p u (l (u, ·))) • (List.ofFn fun u => M u (l (u, ·))).prod = (List.ofFn fun u => Σ_a p u a • M u a).prod
theorem HasBlock.average_choices (h : HasBlock d w 1 (choice fun x : Word (K ⊕ C) q => F (x ∘ inl) (x ∘ inr))) (hp : KeyLaw d' w' p) :
    HasBlock (d + 2 d') (|C| + w' + w) 1 (choice fun κ => Σ_l (p l : ℂ) • F κ l)
```
GibbsDepth/RegionExecutorCells.lean (0 sorry; imports GEO's ExecSupport): tables of a translate in cell coordinates.
```lean
abbrev Pos D := Fin (2 * D) × Fin (2 * D);  abbrev CWire D b S := (Pos D ⊕ Fin b) ⊕ (Fin S ⊕ Fin 2)
def Setup.posOf τ y : Option (Pos D)  (from GEO's cellPos);  posOf_isSome hD;  posOf_injOn hD hτ c (on cellSites τ c)
def Setup.cellWire τ : ProcW Q x b S → Option (CWire D b S)
def Setup.procEntryCell hX N τ x i : Option (CWire D b S × CWire D b S × Fin N.size)     -- TABLE per translate for computes_table
def Setup.siteAt τ c p : Option (cellSites τ c);  siteAt_posOf hD hτ (hy : y ∈ cellSites τ c) (hp : posOf τ y = some p) : siteAt τ c p = some ⟨y, hy⟩
def Setup.unitWire τ c : CWire D b S → Option (cellSites τ c ⊕ (Fin b ⊕ Fin (S + 2)))    -- decoder of the in-place unit of c
theorem Setup.unitWire_cellWire hD hτ (hQ : nbhd {x} S ∩ Q ⊆ cellSites τ c) z :
    (cellWire τ z).bind (unitWire τ c) = some (procUnitEmb ⟨inclusion⟩ z)
theorem Setup.itemOp_eq_procOp hX hD hτ x (hc : ¬ Crosses τ (pos x)) :
    itemOp τ (home τ (pos x)) x = embed (cellSites τ (home τ (pos x))) (extendOp ⟨inclusion⟩ (procOp hX (site x) (x ∘ inl)))
```
So for an in-place unit the hypothesis `hdesc` of unitOp_lcu_proc holds when the description digits decode, through
unitWire ∘ cellWire, to the table entries; and the exact output is GibbsDepth's `itemOp` (times θ).

### 3.3 What remains for RegionCircuitsPoly (blueprint, in this order)
A. DONE except the code of the choices (flag, label, sign digits; law choiceLaw/(1+q⁴δ) by KeyLaw.of_synthesis + KeyLaw.pi)
   and the decoder of a station (identity on Pos).
B. Step block (all units of the region, fixed τ₀, step t): CLS fast_cellItem / station items (compact + access), computes_table
   per gate index, phaseDepth_uses; unit_block per unit, HasBlock.parallel; pullback_data; average_choices + sum_units +
   unitOp_lcu_proc ⇒ exact step: per unit θ^[proc item] · itemOp (cell restriction). Separators: in place `of_letterProj` on
   J ∩ cellSites (fixed), controlled by the sep flag; stations: masked projector (indicator diagonal, per-position blanks).
   Crossing Weyl parts: interpreter entries with Weyl instructions (table of (cellPos, corner) per window position).
C. Loop t < chunk: list_prod_reuse_par (w0 = 1) + pullbackOp_mul_addWord + compress.
D. Stations: HasFamily.labelCoeff on the squares (LabelCut), private uniform label (KeyLaw.uniform) ⇒ q^(-cutExp D) per cut chunk;
   data cell: Weyl of the station labels position by position (CLS Fast.entries_prod with the one-site Heisenberg monoid).
E. Crossing stations (per slot, window register, key label): labelCoeff (winOp) via unit + HasFamily.labelCoeff.
F. (0,0): CLS hasBlock_start. Product over τ₀ of controlled blocks. Final identity with Setup.regionOp: chunks of cellSeq,
   LabelCut.list_prod_eq_sum_labels, θ per record.
CLS (handed back): computes_table, phaseDepth_uses, fast_cellItem, fast_regionItems, fast_padExp, hasBlock_start, entries_prod are
still sorry in GibbsDepth/RegionNumbers.lean / RegionClassical.lean (statements fixed).
