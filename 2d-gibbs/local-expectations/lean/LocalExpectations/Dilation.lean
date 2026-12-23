import GibbsDepth.GateCalculus
import GibbsDepth.GramMatch
import GibbsDepth.WordPhase
import GibbsDepth.FreeCircuits
import GibbsDepth.TorusGeometry

/-!
# Local isometries on blank registers as unitary circuits

The measurement of Section 4.3 is a list of local steps. A step acts on a small region of a finite set of
registers and writes its outcomes into registers that were blank before. As an operator it is an isometry only on
the words that are blank there. Section 6.3 extends the whole list to a local unitary `J₀`.

* `blankProj B` is the projection on the words with the letter `0` at the registers in `B`.
* `IsoStep` is one step: an operator `X` on a region, isometric on the words that are blank on `blank`.
* `IsoStep.exists_gate`: a step agrees with a unitary gate on its region, on the blank words.
* `isoProd l` is the product of the steps of a list, the last step on the left. `Fresh l` says that the blank
  registers of every step are not used by the earlier steps.
* `exists_dilation`: a fresh list of steps agrees with the product of unitary gates on the same regions, on the
  words that are blank at all these registers.
* `supportedOn_circuit_conj`: a circuit with few rounds of gates of bounded diameter moves an operator only to
  nearby registers. The registers have positions on the torus.
-/

noncomputable section
open Matrix Finset GibbsDepth
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}

/-- The projection on the words with the letter `0` on `B`. -/
def blankProj [NeZero q] (B : Finset W) : Op W q := letterProj B 0

theorem blankProj_mul_self [NeZero q] (B : Finset W) : (blankProj B : Op W q) * blankProj B = blankProj B :=
  (letterProj_isProj B 0).sq

theorem blankProj_conjTranspose [NeZero q] (B : Finset W) : (blankProj B : Op W q)ᴴ = blankProj B :=
  (letterProj_isProj B 0).adj

theorem supportedOn_blankProj [NeZero q] (B : Finset W) : SupportedOn B (blankProj B : Op W q) :=
  FreeCircuits.supportedOn_letterProj B 0

theorem blankProj_mul_of_subset [NeZero q] {B B' : Finset W} (h : B ⊆ B') :
    (blankProj B : Op W q) * blankProj B' = blankProj B' := by
  rw [blankProj, blankProj, letterProj, letterProj, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h' : AgreeOn B' i 0
  · have h'' : AgreeOn B i 0 := fun x hx => h' x (h hx)
    rw [if_pos h', if_pos h'', one_mul]
  · rw [if_neg h', mul_zero]

/-- **One local step.** The operator `X` acts on `region`, and it is isometric on the words that are blank on the
registers `blank`. -/
structure IsoStep (W : Type*) [Fintype W] [DecidableEq W] (q : ℕ) [NeZero q] where
  /-- The registers on which the step acts. -/
  region : Finset W
  /-- The registers that have to be blank before the step. -/
  blank : Finset W
  /-- The operator of the step. -/
  X : Op W q
  blank_subset : blank ⊆ region
  supp : SupportedOn region X
  iso : (X * blankProj blank)ᴴ * (X * blankProj blank) = blankProj blank

/-- **A step agrees with a unitary gate on its region**, on the blank words. -/
theorem IsoStep.exists_gate [NeZero q] (p : IsoStep W q) :
    ∃ g : Gate W q, g.supp = p.region ∧ g.IsUnitary ∧
      g.op * blankProj p.blank = p.X * blankProj p.blank := by
  have hP : SupportedOn p.region (blankProj p.blank : Op W q) :=
    (supportedOn_blankProj p.blank).mono p.blank_subset
  have hXP : SupportedOn p.region (p.X * blankProj p.blank) := p.supp.mul hP
  set A := GibbsDepth.restrict p.region (blankProj p.blank : Op W q) with hA
  set B := GibbsDepth.restrict p.region (p.X * blankProj p.blank) with hB
  have eA : embed p.region A = blankProj p.blank := embed_restrict hP
  have eB : embed p.region B = p.X * blankProj p.blank := embed_restrict hXP
  have inj : Function.Injective (embed p.region : Matrix (p.region → Fin q) (p.region → Fin q) ℂ → Op W q) :=
    fun M N h => by rw [← restrict_embed (Z := p.region) M, h, restrict_embed]
  have hgram : Aᴴ * A = Bᴴ * B := by
    apply inj
    rw [map_mul, map_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose, map_star, map_star, eA, eB,
      star_eq_conjTranspose, star_eq_conjTranspose, p.iso, blankProj_conjTranspose, blankProj_mul_self]
  obtain ⟨U, hU, hUA⟩ := exists_unitary_of_gram_eq hgram
  have hU' : embed p.region U ∈ unitary (Op W q) := by
    rw [Unitary.mem_iff] at hU ⊢
    constructor
    · rw [← map_star, ← map_mul, hU.1, map_one]
    · rw [← map_star, ← map_mul, hU.2, map_one]
  refine ⟨Gate.ofUnitary p.region (embed p.region U) (supportedOn_embed _ _) hU', rfl, hU', ?_⟩
  calc embed p.region U * blankProj p.blank = embed p.region U * embed p.region A := by rw [eA]
    _ = p.X * blankProj p.blank := by rw [← map_mul, hUA, eB]

/-- The product of the steps of a list, with the last step on the left. -/
def isoProd [NeZero q] : List (IsoStep W q) → Op W q
  | [] => 1
  | p :: l => p.X * isoProd l

/-- The blank registers of every step are not used by the earlier steps, which stand further to the right. -/
def Fresh [NeZero q] (l : List (IsoStep W q)) : Prop := l.Pairwise fun p p' => Disjoint p.blank p'.region

theorem supportedOn_isoProd [NeZero q] {Z : Finset W} : ∀ {l : List (IsoStep W q)}, (∀ p ∈ l, p.region ⊆ Z) →
    SupportedOn Z (isoProd l)
  | [], _ => SupportedOn.one Z
  | p :: _, h => (p.supp.mono (h p List.mem_cons_self)).mul
      (supportedOn_isoProd fun p' hp' => h p' (List.mem_cons_of_mem p hp'))

/-- The steps of the list `l` before `p` leave the blank registers of `p` blank. -/
theorem isoProd_mul_blankProj [NeZero q] {p : IsoStep W q} {l : List (IsoStep W q)}
    (h : ∀ p' ∈ l, Disjoint p.blank p'.region) {B : Finset W} (hB : p.blank ⊆ B) :
    blankProj p.blank * (isoProd l * blankProj B) = isoProd l * (blankProj B : Op W q) := by
  have h1 : SupportedOn (p.blank)ᶜ (isoProd l) := supportedOn_isoProd fun p' hp' =>
    subset_compl_iff_disjoint_left.mpr (h p' hp')
  rw [← Matrix.mul_assoc, (supportedOn_blankProj p.blank).mul_comm h1 disjoint_compl_right, Matrix.mul_assoc,
    blankProj_mul_of_subset hB]

/-- **The unitary extension of a list of steps.** On the words that are blank at all the registers in `B`, which
contain the blank registers of all steps, the steps agree with a product of unitary gates on the same regions. -/
theorem exists_dilation [NeZero q] (l : List (IsoStep W q)) (hl : Fresh l) {B : Finset W} (hB : ∀ p ∈ l, p.blank ⊆ B) :
    ∃ gs : List (Gate W q), gs.map Gate.supp = l.map IsoStep.region ∧ (∀ g ∈ gs, g.IsUnitary) ∧
      gprod gs * blankProj B = isoProd l * blankProj B := by
  induction l with
  | nil => exact ⟨[], rfl, fun g hg => absurd hg List.not_mem_nil, rfl⟩
  | cons p l ih =>
    obtain ⟨hp, hl'⟩ := List.pairwise_cons.mp hl
    obtain ⟨gs, h1, h2, h3⟩ := ih hl' fun p' hp' => hB p' (List.mem_cons_of_mem p hp')
    obtain ⟨g, hg1, hg2, hg3⟩ := p.exists_gate
    refine ⟨g :: gs, by rw [List.map_cons, List.map_cons, hg1, h1], fun g' hg' => ?_, ?_⟩
    · rcases List.mem_cons.mp hg' with rfl | hg'
      exacts [hg2, h2 g' hg']
    · have h4 := isoProd_mul_blankProj hp (hB p List.mem_cons_self) (l := l)
      calc gprod (g :: gs) * blankProj B = g.op * (gprod gs * blankProj B) := by
            rw [gprod_cons, Matrix.mul_assoc]
        _ = g.op * blankProj p.blank * (isoProd l * blankProj B) := by rw [h3, Matrix.mul_assoc, h4]
        _ = p.X * (blankProj p.blank * (isoProd l * blankProj B)) := by rw [hg3, Matrix.mul_assoc]
        _ = isoProd (p :: l) * blankProj B := by rw [h4, isoProd, Matrix.mul_assoc]

/-- The product of a fresh list of steps is isometric on the blank words. -/
theorem isoProd_iso [NeZero q] (l : List (IsoStep W q)) (hl : Fresh l) {B : Finset W} (hB : ∀ p ∈ l, p.blank ⊆ B) :
    (isoProd l * blankProj B)ᴴ * (isoProd l * blankProj B) = (blankProj B : Op W q) := by
  obtain ⟨gs, -, h2, h3⟩ := exists_dilation l hl hB
  have hU : (gprod gs)ᴴ * gprod gs = 1 := Unitary.star_mul_self_of_mem (gprod_mem_unitary h2)
  rw [← h3, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gprod gs)ᴴ, hU, Matrix.one_mul,
    blankProj_conjTranspose, blankProj_mul_self]

/-! ### Registers with positions -/

section Positions
variable {L : ℕ} (pos : W → Site L)

/-- The registers within distance `r` of the registers in `Z`. -/
def around (Z : Finset W) (r : ℕ) : Finset W := {w | ∃ z ∈ Z, Site.dist (pos z) (pos w) ≤ r}

variable {pos}

omit [DecidableEq W] in
theorem mem_around {Z : Finset W} {r : ℕ} {w : W} : w ∈ around pos Z r ↔ ∃ z ∈ Z, Site.dist (pos z) (pos w) ≤ r := by
  simp [around]

theorem subset_around (Z : Finset W) (r : ℕ) : Z ⊆ around pos Z r := fun z hz =>
  mem_around.mpr ⟨z, hz, by rw [Site.dist_self]; exact Nat.zero_le r⟩

theorem around_around_subset (Z : Finset W) (r r' : ℕ) : around pos (around pos Z r) r' ⊆ around pos Z (r + r') :=
  fun w hw => by
    obtain ⟨y, hy, h1⟩ := mem_around.mp hw
    obtain ⟨z, hz, h2⟩ := mem_around.mp hy
    exact mem_around.mpr ⟨z, hz, (Site.dist_triangle _ (pos y) _).trans (Nat.add_le_add h2 h1)⟩

/-- A round of gates with disjoint supports of diameter at most `r`. -/
def IsRound (pos : W → Site L) (r : ℕ) (l : List (Gate W q)) : Prop :=
  DisjointLayer l ∧ ∀ g ∈ l, ∀ x ∈ g.supp, ∀ y ∈ g.supp, Site.dist (pos x) (pos y) ≤ r

theorem IsRound.reverse {r : ℕ} {l : List (Gate W q)} (h : IsRound pos r l) : IsRound pos r l.reverse :=
  ⟨h.1.reverse, fun g hg => h.2 g (List.mem_reverse.mp hg)⟩

theorem IsRound.cone_subset {r : ℕ} {l : List (Gate W q)} (h : IsRound pos r l) (Z : Finset W) :
    cone l Z ⊆ around pos Z r := by
  rw [cone_subset_iff, h.1.hit_eq_filter]
  refine ⟨subset_around Z r, fun g hg y hy => ?_⟩
  obtain ⟨hgl, hd⟩ := List.mem_filter.mp hg
  obtain ⟨x, hx, hxZ⟩ := not_disjoint_iff.mp (by simpa using hd : ¬ Disjoint g.supp Z)
  exact mem_around.mpr ⟨x, hxZ, h.2 g hgl x hx y hy⟩

theorem cone_rounds_subset {r : ℕ} : ∀ {ls : List (List (Gate W q))}, (∀ l ∈ ls, IsRound pos r l) →
    ∀ Z : Finset W, cone ls.flatten Z ⊆ around pos Z (ls.length * r)
  | [], _, Z => by simpa using subset_around Z 0
  | l :: ls, h, Z => by
    rw [List.flatten_cons, cone_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact ((cone_rounds_subset (fun l' hl' => h l' (List.mem_cons_of_mem l hl')) _).trans fun w hw => by
      obtain ⟨y, hy, h1⟩ := mem_around.mp hw
      exact mem_around.mpr ⟨y, (h l List.mem_cons_self).cone_subset Z hy, h1⟩).trans (around_around_subset Z r _)

/-- **A circuit with few rounds moves operators only to nearby registers.** -/
theorem supportedOn_circuit_conj [NeZero q] {r : ℕ} {ls : List (List (Gate W q))} (h : ∀ l ∈ ls, IsRound pos r l)
    (hU : ∀ g ∈ ls.flatten, g.IsUnitary) {Z : Finset W} {T : Op W q} (hT : SupportedOn Z T) :
    SupportedOn (around pos Z (ls.length * r)) (gprod ls.flatten * T * (gprod ls.flatten)ᴴ) ∧
      SupportedOn (around pos Z (ls.length * r)) ((gprod ls.flatten)ᴴ * T * gprod ls.flatten) := by
  have h' : ∀ l ∈ (ls.map List.reverse).reverse, IsRound pos r l := fun l hl => by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    exact (h l' hl').reverse
  have hlen : (ls.map List.reverse).reverse.length = ls.length := by simp
  constructor
  · have h1 := supportedOn_conj_reverse ls.flatten hT
    rw [ginv_eq_conjTranspose hU, List.reverse_flatten] at h1
    exact h1.mono (hlen ▸ cone_rounds_subset h' Z)
  · have h1 := supportedOn_conj ls.flatten hT
    rw [ginv_eq_conjTranspose hU] at h1
    exact h1.mono (cone_rounds_subset h Z)

end Positions

end LocalExpectations
