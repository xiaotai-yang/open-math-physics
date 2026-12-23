# REC: records of the thermal gates (GW2 of LEG) — GibbsDepth/GateRecords*.lean

## STATE AT THE PAUSE (≈14:00)
FILES (mine):
* GibbsDepth/GateRecordsCode.lean — COMPILES, 0 sorry (checked with chk.sh). Records with m fields of base Q = q^d
  (`Rec m (q^d)`) and their base-q encoding: `GateRecords.smallDigits`, `smallDigits_strictMono`, `bigWord`,
  `lexNum_bigWord` (number of a big-digit string = number of its base-q digits), `bigWord_lt_iff`, `bigWord_injective`,
  `bigEmb : Rec m (q^d) ↪o Rec (m*d) q`, `lead_bigEmb` (first d digits = digits of field 0 = the label).
  Use: abstract records = Rec m Q, label field 0 = index of the gate in l ⇒ `lab k := toLex (smallDigits d k)` is
  StrictMono for free; WordPaths' *_encode_* lemmas transport everything to Rec (m*d) q.
* No other project file. Draft of the next file (sum side): scratchpad/rec/GateRecords_draft.lean (not compiled).

DESIGN AGREED WITH LEG (LEG.md §8–§9):
* One dressing per nonempty slot (inv k / fwd k), radius R = slot radius + r₀ (LEG: conjAt_invOp_eq_dress,
  conjAt_fwdOp_eq_dress, proved); dressSteps grouped into level-i blocks ordered by (pre_i, tile index) — no heights:
  equal pre_i ⇒ disjoint zones, meeting zones ⇒ all steps of the smaller pre_i first in time (code = pre_i·16^i + lower
  tints). This regrouping lemma (LEG's "2c") is MINE and not written yet (OPB's prod_blockLayers_of_commute with
  φ := pre_i should do it).
* Only far letters are dressed; near words sit inside the dense factors U'_t = (1+N_t)U_t (LEG §9).
* Records: PIECE (letter piece, GPiece), SEG (maximal run of Ũ's / U's of one block), QPOW (Q_t^m, one record),
  SCALAR (large numbers, later), HEADER (one per path at Z's site, processor checks l[k] = (j,Z); label = index k).
* Op order = expOps order (left dressing: keys desc, bins desc; factors; right dressing: keys asc, bins asc).
  Path order = op order except: inside a slot the factor records come first (then left, then right dressing);
  inside a word letters in list order; inside a letter head, events outermost-first (= time order in every
  interval, so interval simplex weights, legDeg are running sums), core, tail, defects. Reversals in the op key
  are by a constant (BIG − x), so no counts/claims are needed for op positions.
* Exact identity first (natural coefficients, actual operators); boundedness for GW3 by a generic rescaling +
  running-credit wrapper (credit inside a slot: letters supply, dressing records consume, last record absorbs).

OPEN, next concrete steps (in order):
1. GateRecords.lean (sum side, draft in scratchpad): ExpConfig, base, dressKey/dressIdx/dressKeys/dressBins,
   expOps/expWord/expCoef; theorem hasSum_expCoef_smul : HasSum (expCoef • expWord) (corr − 1) from OPB's
   corr_sub_one_hasSum(_long) + conjAt_*_eq_dress + block regrouping + binU = nearProp·U, binUinv = Ũ·∑Q^m·nearPropInv
   + glOp_eq_sum_sides (all inputs exist except OPB's GW1 proof and my regrouping lemma).
2. GateRecordsPath.lean: semantic record SRec (~35 fields, listed in the draft notes), serializer in path order,
   op/ini/nxt/fin, path sum on Rec m Q, then encoding via bigEmb; statements same / lab_mono / rest / value
   (WordPaths.norm_sum_only_encode_sub_le_of_configs: hword, hcoef, hinj, hsurj).
3. Proofs: hword (op-order list = expOps), hcoef (running sums = simplexWeight prefix form, legCoef', kernel moment
   at the core), hinj, hsurj (parsing; the longest part), generic credit wrapper for Small.
POINTS FOR OTHERS: ThermalExpansions allows any Nodup list l: the circuits can only check label ↔ (j,Z) via the
HEADER record's processor (local table), never in ini (table of l). GW3 (CHN) needs records to carry site fields
(readSite px py): to be appended (FMT `append`) or added as fields. LEG asked for the FORM of the weights for the
credit: per record kind an explicit scale λ_r ≥ block scale of its op, and per letter ∏ |own factor|·λ_r ≤
ζ^{#records} π^{-(credit consumed by its share of the dressing)} — not yet sent in final form.
