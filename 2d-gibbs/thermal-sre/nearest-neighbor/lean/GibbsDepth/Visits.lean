import GibbsDepth.Resolved
import GibbsDepth.HidingCode
import GibbsDepth.TorusGeometry

/-!
# The global induction of the change of scale (Section 18.6)

The torus is cut into tiles. A *visit* of a tile changes the input on a block of tiles near it, deletes the
weak gates with center in it, and produces one local operation on a patch. The tiles are visited in a fixed
order. `resolved_stages` proves by induction that all gates disappear and that the operations are recorded in
order, once this is known for a single visit.

The second part constructs the visits. Tiles are labelled by `Fin n × Fin n` with `6 ∣ n`. The block of a
tile consists of the `3 × 3` tiles around it, and its patch of the `5 × 5` tiles around it.
* For every residue class modulo `3` the blocks partition the torus (`exists_unique_block`), so after nine
  stages every tile has been changed nine times and visited once.
* Patches of different tiles in one class modulo `6` are disjoint (`disjoint_patch`), so every stage consists of
  four rounds.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

/-! ### The abstract induction -/

/-- One visit: the tiles whose input changes, the tiles whose gates are deleted, and the patch. -/
structure Visit (𝓑 V : Type*) where
  blk : Finset 𝓑
  del : Finset 𝓑
  patch : Finset V

namespace Visits
variable {L q : ℕ} [NeZero L] {𝓑 : Type*} [Fintype 𝓑] [DecidableEq 𝓑] (π : Site L → 𝓑)

/-- The list without the gates whose centers lie in the tiles marked by `D`. -/
def keep (D : 𝓑 → Prop) (l : List (WGate L q)) : List (WGate L q) := by
  classical exact l.filter fun e => decide (¬ D (π e.center))

/-- The operators after some visits: new inputs of the class `new` on the tiles in `B`, the old inputs `ρ` on
the other tiles, and no gates with centers in the tiles in `D`. -/
def After (new : ∀ b, Op {x // π x = b} q → Prop) (ρ : ∀ b, Op {x // π x = b} q) (B D : 𝓑 → Prop)
    (l : List (WGate L q)) (A : Op (Site L) q) : Prop :=
  ∃ ρ' : ∀ b, Op {x // π x = b} q, (∀ b, B b → new b (ρ' b)) ∧ (∀ b, ¬ B b → ρ' b = ρ b) ∧
    A = wprod (keep π D l) * fiberOp π ρ' * (wprod (keep π D l))ᴴ

/-- One visit is possible for every sublist of `l₀`, all inputs of the class `old` on the block, and
arbitrary inputs on the other tiles. -/
def VisitOK (η : ℝ) (l₀ : List (WGate L q)) (old new : ∀ b, Op {x // π x = b} q → Prop)
    (w : Visit 𝓑 (Site L)) : Prop :=
  ∀ l : List (WGate L q), l.Sublist l₀ → ∀ ρ : ∀ b, Op {x // π x = b} q, (∀ b ∈ w.blk, old b (ρ b)) →
    Resolved η (After π new ρ (· ∈ w.blk) (· ∈ w.del) l) [w.patch]
      (wprod l * fiberOp π ρ * (wprod l)ᴴ)

/-- All tiles are of the class `good`. -/
def State (good : ∀ b, Op {x // π x = b} q → Prop) (l : List (WGate L q)) (A : Op (Site L) q) : Prop :=
  ∃ ρ : ∀ b, Op {x // π x = b} q, (∀ b, good b (ρ b)) ∧ A = wprod l * fiberOp π ρ * (wprod l)ᴴ

variable {π} {η : ℝ} {l₀ l : List (WGate L q)} {old new : ∀ b, Op {x // π x = b} q → Prop}
  {B B' D D' : 𝓑 → Prop} {A : Op (Site L) q}

omit [Fintype 𝓑] [DecidableEq 𝓑] in
theorem keep_sublist (D : 𝓑 → Prop) (l : List (WGate L q)) : (keep π D l).Sublist l := by
  classical exact List.filter_sublist

omit [Fintype 𝓑] [DecidableEq 𝓑] in
theorem keep_keep (l : List (WGate L q)) : keep π D' (keep π D l) = keep π (fun b => D b ∨ D' b) l := by
  classical
  rw [keep, keep, keep, List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  by_cases h : D (π e.center) <;> by_cases h' : D' (π e.center) <;> simp [h, h']

omit [Fintype 𝓑] [DecidableEq 𝓑] in
theorem keep_false (h : ∀ b, ¬ D b) (l : List (WGate L q)) : keep π D l = l := by
  classical
  rw [keep, List.filter_eq_self]
  intro e _
  simpa using h _

omit [Fintype 𝓑] [DecidableEq 𝓑] in
theorem keep_true (h : ∀ b, D b) (l : List (WGate L q)) : keep π D l = [] := by
  classical
  rw [keep, List.filter_eq_nil_iff]
  intro e _
  simpa using h _

omit [DecidableEq 𝓑] in
theorem After.congr {ρ : ∀ b, Op {x // π x = b} q} (h : After π new ρ B D l A) (hB : ∀ b, B b ↔ B' b)
    (hD : ∀ b, D b ↔ D' b) : After π new ρ B' D' l A := by
  obtain rfl : B = B' := funext fun b => propext (hB b)
  obtain rfl : D = D' := funext fun b => propext (hD b)
  exact h

omit [DecidableEq 𝓑] in
/-- **One stage.** The blocks of the visits are disjoint, so every visit finds the old inputs. -/
theorem resolved_stage {vs : List (Visit 𝓑 (Site L))} (hvs : ∀ w ∈ vs, VisitOK π η l₀ old new w)
    (hd : vs.Pairwise fun w w' => Disjoint w.blk w'.blk) (hl : l.Sublist l₀)
    {ρ : ∀ b, Op {x // π x = b} q} (hρ : ∀ w ∈ vs, ∀ b ∈ w.blk, old b (ρ b)) :
    Resolved η (After π new ρ (fun b => ∃ w ∈ vs, b ∈ w.blk) (fun b => ∃ w ∈ vs, b ∈ w.del) l)
      (vs.map Visit.patch) (wprod l * fiberOp π ρ * (wprod l)ᴴ) := by
  induction vs generalizing l ρ with
  | nil =>
    refine ⟨ρ, by simp, fun b _ => rfl, ?_⟩
    rw [keep_false (by simp)]
  | cons w vs ih =>
    obtain ⟨hw, hd'⟩ := List.pairwise_cons.mp hd
    have h1 := hvs w List.mem_cons_self l hl ρ (hρ w List.mem_cons_self)
    rw [List.map_cons, ← List.singleton_append]
    refine Resolved.append (h1.mono (fun A' hA' => ?_) le_rfl)
    obtain ⟨ρ₁, hnew, hsame, rfl⟩ := hA'
    have h2 := ih (fun w' hw' => hvs w' (List.mem_cons_of_mem _ hw')) hd'
      ((keep_sublist (π := π) (· ∈ w.del) l).trans hl) (ρ := ρ₁) (fun w' hw' b hb => by
        rw [hsame b fun hb' => disjoint_left.mp (hw w' hw') hb' hb]
        exact hρ w' (List.mem_cons_of_mem _ hw') b hb)
    refine h2.mono (fun A'' hA'' => ?_) le_rfl
    obtain ⟨ρ₂, hnew₂, hsame₂, rfl⟩ := hA''
    refine ⟨ρ₂, fun b hb => ?_, fun b hb => ?_, ?_⟩
    · by_cases h : ∃ w' ∈ vs, b ∈ w'.blk
      · exact hnew₂ b h
      · rw [hsame₂ b h]
        obtain ⟨w', hw', hb⟩ := hb
        rcases List.mem_cons.mp hw' with rfl | hw'
        · exact hnew b hb
        · exact absurd ⟨w', hw', hb⟩ h
    · rw [hsame₂ b fun ⟨w', hw', h⟩ => hb ⟨w', List.mem_cons_of_mem _ hw', h⟩,
        hsame b fun h => hb ⟨w, List.mem_cons_self, h⟩]
    · rw [keep_keep]
      have e : (fun b => b ∈ w.del ∨ ∃ w' ∈ vs, b ∈ w'.del) = fun b => ∃ w' ∈ w :: vs, b ∈ w'.del := by
        funext b; simp
      rw [e]
      rfl

omit [DecidableEq 𝓑] in
/-- One stage in which every tile is changed once. -/
theorem resolved_full_stage {vs : List (Visit 𝓑 (Site L))} (hvs : ∀ w ∈ vs, VisitOK π η l₀ old new w)
    (hd : vs.Pairwise fun w w' => Disjoint w.blk w'.blk) (hcov : ∀ b, ∃ w ∈ vs, b ∈ w.blk)
    (hl : l.Sublist l₀) (hA : State π old l A) :
    Resolved η (State π new (keep π (fun b => ∃ w ∈ vs, b ∈ w.del) l)) (vs.map Visit.patch) A := by
  obtain ⟨ρ, hρ, rfl⟩ := hA
  refine (resolved_stage hvs hd hl (fun w _ b _ => hρ b)).mono (fun A' hA' => ?_) le_rfl
  obtain ⟨ρ', hnew, -, rfl⟩ := hA'
  exact ⟨ρ', fun b => hnew b (hcov b), rfl⟩

omit [DecidableEq 𝓑] in
/-- **The induction over the stages.** Every stage changes the input of every tile once, from the class
`good (j + 1)` to the class `good j`. -/
theorem resolved_stages {good : ℕ → ∀ b, Op {x // π x = b} q → Prop} {N : ℕ}
    {stages : List (List (Visit 𝓑 (Site L)))}
    (hvs : ∀ vs ∈ stages, ∀ w ∈ vs, ∀ j < N, VisitOK π η l₀ (good (j + 1)) (good j) w)
    (hd : ∀ vs ∈ stages, vs.Pairwise fun w w' => Disjoint w.blk w'.blk)
    (hcov : ∀ vs ∈ stages, ∀ b, ∃ w ∈ vs, b ∈ w.blk) (hN : stages.length ≤ N) (hl : l.Sublist l₀)
    (hA : State π (good stages.length) l A) :
    Resolved η (State π (good 0) (keep π (fun b => ∃ w ∈ stages.flatten, b ∈ w.del) l))
      (stages.flatten.map Visit.patch) A := by
  induction stages generalizing l A with
  | nil =>
    rw [keep_false (by simp)]
    exact hA
  | cons vs stages ih =>
    rw [List.length_cons] at hN hA
    have h1 := resolved_full_stage (fun w hw => hvs vs List.mem_cons_self w hw stages.length (by omega))
      (hd vs List.mem_cons_self) (hcov vs List.mem_cons_self) hl hA
    rw [List.flatten_cons, List.map_append]
    refine Resolved.append (h1.mono (fun A' hA' => ?_) le_rfl)
    have h2 := ih (fun vs' h => hvs vs' (List.mem_cons_of_mem _ h))
      (fun vs' h => hd vs' (List.mem_cons_of_mem _ h)) (fun vs' h => hcov vs' (List.mem_cons_of_mem _ h))
      (by omega) ((keep_sublist (π := π) _ l).trans hl) hA'
    rw [keep_keep] at h2
    have e : (fun b => (∃ w ∈ vs, b ∈ w.del) ∨ ∃ w ∈ stages.flatten, b ∈ w.del) =
        fun b => ∃ w ∈ vs ++ stages.flatten, b ∈ w.del := by
      funext b; simp [or_and_right, exists_or]
    rwa [e] at h2

end Visits

/-! ### Tiles, blocks and patches -/

namespace Blocks
open TorusGeometry
variable {L n : ℕ} [NeZero L]

/-- Congruent labels at a small cyclic distance are equal. -/
theorem eq_of_mod_eq {d a b : ℕ} (hdn : d ∣ n) (ha : a < n) (hb : b < n) (h : a % d = b % d)
    (hab : arcDist n a b < d) : a = b := by
  haveI : NeZero n := ⟨by omega⟩
  rw [← arcDist_eq_zero ha hb]
  rw [arcDist, cyc] at hab ⊢
  set z : ZMod n := (a : ZMod n) - (b : ZMod n) with hz
  have h1 : (d : ℤ) ∣ z.valMinAbs := by
    have h2 : ((z.valMinAbs : ℤ) : ZMod n) = (((a : ℤ) - b : ℤ) : ZMod n) := by
      rw [ZMod.coe_valMinAbs, hz]; push_cast; rfl
    have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h2
    have h4 : (d : ℤ) ∣ ((a : ℤ) - b) - z.valMinAbs := (Int.natCast_dvd_natCast.mpr hdn).trans h3
    have h5 : (d : ℤ) ∣ (a : ℤ) - b := by
      have := (Nat.modEq_iff_dvd (n := d) (a := b) (b := a)).mp h.symm
      exact this
    have := dvd_sub h5 h4
    simpa using this
  have h6 : d ∣ z.valMinAbs.natAbs := Int.natCast_dvd.mp h1
  exact Nat.eq_zero_of_dvd_of_lt h6 hab

/-- The tile of a site. -/
def cell (hn : 1 ≤ n) (x : Site L) : Fin n × Fin n :=
  (⟨arcIdx n x.1, arcIdx_lt hn x.1⟩, ⟨arcIdx n x.2, arcIdx_lt hn x.2⟩)

/-- Two labels at cyclic distance at most `j` in both directions. -/
def Close (j : ℕ) (b b' : Fin n × Fin n) : Prop :=
  arcDist n b.1 b'.1 ≤ j ∧ arcDist n b.2 b'.2 ≤ j

instance (j : ℕ) (b b' : Fin n × Fin n) : Decidable (Close j b b') := inferInstanceAs (Decidable (_ ∧ _))

theorem Close.symm {j : ℕ} {b b' : Fin n × Fin n} (h : Close j b b') : Close j b' b := by
  rw [Close, arcDist_comm, arcDist_comm n b'.2]; exact h

theorem Close.trans {i j : ℕ} {b b' b'' : Fin n × Fin n} (h : Close i b b') (h' : Close j b' b'') :
    Close (i + j) b b'' :=
  ⟨(arcDist_triangle n _ _ _).trans (add_le_add h.1 h'.1), (arcDist_triangle n _ _ _).trans
    (add_le_add h.2 h'.2)⟩

theorem Close.refl (j : ℕ) (b : Fin n × Fin n) : Close j b b := by
  constructor <;> rw [arcDist_self] <;> exact Nat.zero_le _

/-- The tiles at distance at most `j` from the tile `b`. -/
def around (j : ℕ) (b : Fin n × Fin n) : Finset (Fin n × Fin n) := {b' | Close j b' b}

theorem mem_around {j : ℕ} {b b' : Fin n × Fin n} : b' ∈ around j b ↔ Close j b' b := by simp [around]

/-- The sites of these tiles. -/
def patchOf (hn : 1 ≤ n) (j : ℕ) (b : Fin n × Fin n) : Finset (Site L) := {x | Close j (cell hn x) b}

theorem mem_patchOf {hn : 1 ≤ n} {j : ℕ} {b : Fin n × Fin n} {x : Site L} :
    x ∈ patchOf hn j b ↔ Close j (cell hn x) b := by simp [patchOf]

theorem patchOf_eq_tileSites (hn : 1 ≤ n) (j : ℕ) (b : Fin n × Fin n) :
    patchOf (L := L) hn j b = tileSites (cell hn) (around j b) := by
  ext x; rw [mem_patchOf, mem_tileSites, mem_around]

/-- Moving by at most `i` tile sides changes the label by at most `i`. -/
theorem close_cell_of_dist_le (hn : 1 ≤ n) {i : ℕ} {x y : Site L} (h : Site.dist x y ≤ i * (L / n)) :
    Close i (cell hn x) (cell hn y) :=
  ⟨arcDist_le_of_cyc_le hn ((Site.cyc_fst_le x y).trans h),
    arcDist_le_of_cyc_le hn ((Site.cyc_snd_le x y).trans h)⟩

theorem mem_patchOf_of_dist_le {hn : 1 ≤ n} {i j : ℕ} {b : Fin n × Fin n} {x y : Site L}
    (hx : x ∈ patchOf hn j b) (h : Site.dist x y ≤ i * (L / n)) : y ∈ patchOf hn (i + j) b := by
  rw [mem_patchOf] at hx ⊢
  exact (close_cell_of_dist_le hn h).symm.trans hx

theorem diamLE_patchOf (hn : 1 ≤ n) (j : ℕ) (b : Fin n × Fin n) :
    DiamLE (patchOf (L := L) hn j b) ((4 * j + 2) * (L / n + 1)) := by
  intro x hx y hy
  have h := (mem_patchOf.mp hx).trans (mem_patchOf.mp hy).symm
  have h1 := cyc_lt_of_arcDist_le hn h.1
  have h2 := cyc_lt_of_arcDist_le hn h.2
  have h3 : Site.dist x y = cyc (x.1 - y.1) + cyc (x.2 - y.2) := rfl
  rw [h3]
  have e : (4 * j + 2) * (L / n + 1) = (j + j + 1) * (L / n + 1) + (j + j + 1) * (L / n + 1) := by ring
  rw [e]
  exact add_le_add h1.le h2.le

/-! ### The order of the visits -/

/-- A label close to `x` in a given residue class modulo `3`. -/
theorem exists_close_mod {x i : ℕ} (hn : 6 ∣ n) (hn1 : 1 ≤ n) (hx : x < n) (hi : i < 3) :
    ∃ y < n, y % 3 = i ∧ arcDist n x y ≤ 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have h6 : 6 ≤ n := Nat.le_of_dvd hn1 hn
  have h3 : 3 ∣ n := (by norm_num : 3 ∣ 6).trans hn
  obtain ⟨m, rfl⟩ := h3
  rcases (by omega : x % 3 = i ∨ (x + 1) % 3 = i ∨ (x + 2) % 3 = i) with h | h | h
  · exact ⟨x, hx, h, by rw [arcDist_self]; exact Nat.zero_le _⟩
  · by_cases hx' : x + 1 < 3 * m
    · refine ⟨x + 1, hx', h, ?_⟩
      rw [arcDist_comm, arcDist_of_le (Nat.le_succ x) hx']
      omega
    · refine ⟨0, by omega, by omega, ?_⟩
      rw [arcDist_of_le (Nat.zero_le x) hx]
      omega
  · by_cases hx' : 1 ≤ x
    · refine ⟨x - 1, by omega, by omega, ?_⟩
      rw [arcDist_of_le (Nat.sub_le x 1) hx]
      omega
    · obtain rfl : x = 0 := by omega
      refine ⟨3 * m - 1, by omega, by omega, ?_⟩
      rw [arcDist_comm, arcDist_of_le (Nat.zero_le _) (by omega)]
      omega

/-- The residue class of a tile label modulo `d`. -/
def residue (d : ℕ) (b : Fin n × Fin n) : ℕ × ℕ := (b.1 % d, b.2 % d)

theorem eq_of_residue_eq {d j : ℕ} (hdn : d ∣ n) {b b' : Fin n × Fin n} (h : residue d b = residue d b')
    (hc : Close j b b') (hj : j < d) : b = b' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext (eq_of_mod_eq hdn b.1.2 b'.1.2 h1 (hc.1.trans_lt hj)))
    (Fin.ext (eq_of_mod_eq hdn b.2.2 b'.2.2 h2 (hc.2.trans_lt hj)))

/-- **The blocks of one class modulo `3` cover the torus.** -/
theorem exists_block (hn : 6 ∣ n) (hn1 : 1 ≤ n) (b : Fin n × Fin n) {i : ℕ × ℕ} (hi : i.1 < 3 ∧ i.2 < 3) :
    ∃ b₀ : Fin n × Fin n, residue 3 b₀ = i ∧ b ∈ around 1 b₀ := by
  obtain ⟨y, hy, h1, h2⟩ := exists_close_mod hn hn1 b.1.2 hi.1
  obtain ⟨y', hy', h1', h2'⟩ := exists_close_mod hn hn1 b.2.2 hi.2
  exact ⟨(⟨y, hy⟩, ⟨y', hy'⟩), Prod.ext h1 h1', mem_around.mpr ⟨h2, h2'⟩⟩

/-- The blocks of one class modulo `3` are disjoint. -/
theorem disjoint_block (hn : 6 ∣ n) {b b' : Fin n × Fin n} (hne : b ≠ b')
    (h : residue 3 b = residue 3 b') : Disjoint (around 1 b) (around 1 b') := by
  rw [disjoint_left]
  intro a ha ha'
  exact hne (eq_of_residue_eq ((by norm_num : 3 ∣ 6).trans hn) h
    ((mem_around.mp ha).symm.trans (mem_around.mp ha')) (by norm_num))

/-- The patches of one class modulo `6` are disjoint. -/
theorem disjoint_patchOf (hn : 6 ∣ n) (hn1 : 1 ≤ n) {j : ℕ} (hj : j ≤ 2) {b b' : Fin n × Fin n}
    (hne : b ≠ b') (h : residue 6 b = residue 6 b') :
    Disjoint (patchOf (L := L) hn1 j b) (patchOf hn1 j b') := by
  rw [disjoint_left]
  intro x hx hx'
  exact hne (eq_of_residue_eq hn h ((mem_patchOf.mp hx).symm.trans (mem_patchOf.mp hx')) (by omega))

/-- The labels in one class modulo `6`. The class is `i + 3 j` with `i` modulo `3` and `j` modulo `2`. -/
def labelsOf (n : ℕ) (i j : ℕ × ℕ) : List (Fin n × Fin n) :=
  (univ.filter fun b => residue 6 b = (i.1 + 3 * j.1, i.2 + 3 * j.2)).toList

/-- The nine classes modulo `3`. -/
def threes : List (ℕ × ℕ) := (List.range 3).flatMap fun a => (List.range 3).map fun b => (a, b)

/-- The four rounds of one stage. -/
def twos : List (ℕ × ℕ) := (List.range 2).flatMap fun a => (List.range 2).map fun b => (a, b)

theorem length_threes : threes.length = 9 := by decide

theorem length_twos : twos.length = 4 := by decide

theorem mem_threes {i : ℕ × ℕ} : i ∈ threes ↔ i.1 < 3 ∧ i.2 < 3 := by
  simp [threes, Prod.ext_iff]

theorem mem_twos {i : ℕ × ℕ} : i ∈ twos ↔ i.1 < 2 ∧ i.2 < 2 := by
  simp [twos, Prod.ext_iff]

theorem mem_labelsOf {i j : ℕ × ℕ} {b : Fin n × Fin n} :
    b ∈ labelsOf n i j ↔ residue 6 b = (i.1 + 3 * j.1, i.2 + 3 * j.2) := by simp [labelsOf]

/-- The class modulo `3` of a class modulo `6`. -/
theorem residue_three {i j : ℕ × ℕ} (hi : i.1 < 3 ∧ i.2 < 3) {b : Fin n × Fin n}
    (h : residue 6 b = (i.1 + 3 * j.1, i.2 + 3 * j.2)) : residue 3 b = i := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext ?_ ?_ <;> simp only [residue] <;> omega

theorem exists_round {i : ℕ × ℕ} {b : Fin n × Fin n} (h : residue 3 b = i) :
    ∃ j ∈ twos, b ∈ labelsOf n i j := by
  obtain rfl := h
  refine ⟨((b.1 % 6) / 3, (b.2 % 6) / 3), mem_twos.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
    mem_labelsOf.mpr (Prod.ext ?_ ?_)⟩ <;> simp only [residue] <;> omega

/-- All labels in the class `i` modulo `3`, in the order of the rounds. -/
def stageLabels (n : ℕ) (i : ℕ × ℕ) : List (Fin n × Fin n) := (twos.map fun j => labelsOf n i j).flatten

theorem mem_stageLabels {i : ℕ × ℕ} (hi : i.1 < 3 ∧ i.2 < 3) {b : Fin n × Fin n} :
    b ∈ stageLabels n i ↔ residue 3 b = i := by
  constructor
  · intro h
    obtain ⟨l, hl, hb⟩ := List.mem_flatten.mp h
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    exact residue_three hi (mem_labelsOf.mp hb)
  · intro h
    obtain ⟨j, hj, hb⟩ := exists_round h
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, hb⟩

theorem nodup_labelsOf (i j : ℕ × ℕ) : (labelsOf n i j).Nodup := nodup_toList _

theorem nodup_stageLabels (i : ℕ × ℕ) : (stageLabels n i).Nodup := by
  rw [stageLabels, List.nodup_flatten]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hl
    exact nodup_labelsOf i j
  · rw [List.pairwise_map]
    have h2 : twos.Nodup := by decide
    refine h2.imp fun {j j'} hne b hb hb' => hne ?_
    have h := (mem_labelsOf.mp hb).symm.trans (mem_labelsOf.mp hb')
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (by omega) (by omega)

end Blocks

end GibbsDepth
