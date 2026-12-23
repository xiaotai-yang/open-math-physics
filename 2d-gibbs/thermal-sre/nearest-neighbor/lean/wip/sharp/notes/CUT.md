# CUT: label cut (E3), interpreter (E5), region executor (E4+E5)

Files: GibbsDepth/LabelCut.lean (PROVED, 699 lines), GibbsDepth/GateInterpreter.lean (PROVED, 489 lines; GateNet now also has
gate_idx_one, coef_one; runGates_eq_sum needs u i ≠ v i). Axioms: propext, Classical.choice, Quot.sound only.
TARGET for the region circuits (fixed with GEO): `Exec.RegionCircuitsPoly q` in GibbsDepth/ExecCells.lean (GEO's definitions).
later GibbsDepth/RegionExecutor*.lean.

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
## 3. Region executor: design
RESOURCES (coordinator, 13:30): blanks ≤ C #data + m (b log m)^K + (S b log m)^K (1 + m/B), free depth ≤ (S B b log m)^K, any B ≥ 1.
So: per cell ≤ S^K' ≤ D² blanks (current item, processor blanks reused with a counter as in HasBlock.powerSum/list_prod_reuse);
per record only digits·polylog (sorting, scans); per station poly(S) (Φ copy of one D×D square, ONE item description at a time).
Hardware descriptions: the table of a cell is hard-wired and read SEQUENTIALLY (site after site); one marker per cell in the sorts;
at every step of the stations, each cell writes the description of its current site into its marker, a join hands it to the
stations whose current item is at that site, then everything is undone. Multiplicities: per cell, sequentially over (site, gate, label).
Parameters: K₁ = (2S+1)² (ball), Δ = 2S+2, M translates, cell side D = M Δ, chunk length B. Choose M ≥ 8 K₁ ln q,
B ≥ 32 D² ln q (both poly(S)); δ (net) = 1/(q⁴ S_g), S_g = S((2S+1)² + b + S) = number of gate entries of one processor.
KEY = GEO's slots: flag + record (b digits) + crossing label (2 K₁ uniform digits). Only crossing records read their label.
For a key with the records r₁..rₙ (initial segment of slots):
1. TRANSLATE τ = first τ < M with n_cr(τ) ≤ 2n/M (exists: a ball meets walls of at most 2 translates). Classical, from the key; all
   regions compute the same τ. Cells = mesh of side D shifted by τΔ(1,1), cut by the box. Region ρ owns the cells with corner in its
   base box (side nr, multiple of D); Q ρ = base box + margin D; 4 rounds (GEO). The region circuit is a CHOICE over τ of fixed-τ circuits.
2. CROSSING record r (ball meets ≥ 2 cells): op r = ∑_λ c_λ(op r) ⊗_cells weyl(λ|cell). The number c_λ(op r) is a STATION TASK of the
   region owning the cell of loc r; the Weyl parts are ITEMS of the touched cells. Label λ = key digits (shared between regions).
3. ITEMS of a cell: internal records (ball ∩ box ⊆ cell), Weyl parts, separators P_c = letterProj (J ∩ c) w (both ends, and between
   consecutive items of different epochs), sorted by record string. Chunks of B items; all but the LAST chunk are STATION TASKS (private
   uniform label on the cell, cost q^{2D²}); the data cell applies heisOp (heisProd of the chunk labels) (classical tree), then runs the
   last chunk IN PLACE. Light and heavy cells are the same code (light = one chunk). Unused stations: empty task, label 0, factor 1.
4. ONE ITEM MACHINE runs ≤ B items on a D×D register: internal record = interpreter with the description of the processor of its site
   (looked up in a hard-wired table, one entry per site) and private gate choices; Weyl part = controlled Weyl (depth 2); separator =
   controlled letter projection. In place: register = data cell. Station: register = one half of Φ, wrapped by HasFamily.labelCoeff.
   Crossing task = the item machine with one item on the square around the ball.
5. NUMBERS a of the net: every record is interpreted exactly once (in place or at a station), so the LCU of the choices costs exactly
   (1+q⁴δ)^{S_g} per record. The numbers a(x, i, l) of site x are applied ONCE per region with multiplicity: count (CLS) + pow_digits.
6. NORMALIZATION: label costs q^{2K₁ n_cr + 2D² n_p}, n_cr ≤ 2n/M, n_p ≤ 8n/B. Region ρ₀ pads with integer exponents:
   (c₁⁻¹)^{n-μ₁n_cr-μ₂n_p} (c₁^{-μ₁} q^{2K₁})^{n_cr} (c₁^{-μ₂} q^{2D²})^{n_p}, μ₁ = M/4, μ₂ = B/16, c₁ = q^{2K₁/μ₁ + 2D²/μ₂} ≤ e².
   ρ₀ also applies ini/nxt/fin and kills keys whose used slots are not an initial segment.
OUTPUT: G ρ κ = [ρ₀: coef · valid · padding] · ∏_{crossing r of ρ} c_{λ_r}(op r) · ⊗_{cells c of ρ} q^{-2D² p_c} cellSeq_c · (1+q⁴δ)^{-S_g n_ρ}
ASSEMBLY: E_λ ∏_ρ G ρ κ = c^{-n} coef(r) sepWord(r), c = c₁ (1+q⁴δ)^{S_g} ≤ e³; with GEO's sum_slotLaw (λ_GEO = ζ q^b c) this is
(1+λ_GEO)^{-m} X.run, α = (1+λ_GEO)^m ≤ 1 + 1/E.
Algebra needed: (A) multilinearity of sepWord in the ops (label sum), (B) factorization of sepWord over cells (ops in different cells
commute, P = ⊗ P_c), (C) separators inside a cell collapse (P_c² = P_c), (D) chunks, (E) LabelCut.

## 4. Needs
CLS: Fast.sort / count / nth / lookup / compact / scan / add_num (as in CLS.md); a constant (hard-wired) table as a Computes;
the pull-back of a family along a computation: Computes f → HasFamily over the output register of f → HasFamily of A ∘ f.
FMT: the slot record = b digits ⊕ 2K₁ label digits (only my region operators read them). Processors: I use the gates of the free
circuit of depth S behind `HasBlock S S 1 (choice A)` (FreeLayerOn.exists_gates), phases absorbed into gates.
