import LocalExpectations.Clusters
import LocalExpectations.RandomPrograms

/-!
# Positions of sites as numbers

The sites of an observable are known only at run time. The tables for the queries are indexed by the
position of one site, the base point, and by the offsets of the other sites from it. For sites at a distance
of at most `D` the offsets are numbers of at most `2 D` for each coordinate, so the number of rows is at
most a constant times `L²` times a power of `D`.

* `RowBit L k o` are the names of the bits in a row: a set of indices, the coordinates of the base point,
  and the offsets. `rowBits` writes a row, `rowSet` and `rowSite` read it. `rowSite_rowBits`: this gives
  back the right sites.
* `size_offset`, `size_rowBits`, `size_near`: the numbers of gates for an offset, for a row, and for the
  test which pairs of sites are close to each other.
-/

noncomputable section
open Matrix Finset GibbsDepth

namespace LocalExpectations

open Source

/-! ### Positions of sites in registers -/

section Positions
variable {V : Type*} {S : Source V} {L k : ℕ} [NeZero L]

/-- A coordinate of a site: the first one for `false`, and the second one for `true`. -/
def coordOf (c : Bool) (y : Site L) : ZMod L := if c then y.2 else y.1

omit [NeZero L] in
theorem Site.ext_coord {y z : Site L} (h : ∀ c, coordOf c y = coordOf c z) : y = z :=
    Prod.ext (h false) (h true)

/-- The difference of two coordinates with an offset, from the numbers that are stored. -/
theorem val_sub_add (a b : ZMod L) (D : ℕ) : (a - b + D).val = (a.val + (L - b.val) + D) % L := by
  have h1 : ((a.val + (L - b.val) + D : ℕ) : ZMod L) = a - b + D := by
    push_cast
    rw [Nat.cast_sub (ZMod.val_lt b).le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self,
        zero_sub]
    ring
  rw [← h1, ZMod.val_natCast]

omit [NeZero L] in
/-- Near coordinates have small offsets. -/
theorem val_add_le {a : ZMod L} {D : ℕ} (h : cyc a ≤ D) : (a + (D : ZMod L)).val ≤ 2 * D := by
  rw [cyc] at h
  have h1 : 0 ≤ a.valMinAbs + D := by omega
  have h2 : (((a.valMinAbs + D).toNat : ℕ) : ZMod L) = a + D := by
    have h3 : (((a.valMinAbs + D).toNat : ℤ) : ZMod L) = ((a.valMinAbs + D : ℤ) : ZMod L) := by
      rw [Int.toNat_of_nonneg h1]
    rw [Int.cast_natCast] at h3
    rw [h3, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
  rw [← h2, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

/-- The cost of the difference of two coordinates. -/
theorem size_offset {a b : V → ZMod L} (ha : NatSize S 0 fun v => (a v).val)
    (hb : NatSize S 0 fun v => (b v).val) {D W : ℕ} (hW : 2 * L + D < 2 ^ W) :
    NatSize S (45 * W ^ 2) fun v => (a v - b v + D).val := by
  have hL : 0 < L := NeZero.pos L
  have ha' (v : V) := ZMod.val_lt (a v)
  have hb' (v : V) := ZMod.val_lt (b v)
  have hW1 : 1 ≤ W := by
    by_contra h
    have : W = 0 := by omega
    rw [this, pow_zero] at hW
    omega
  have h1 := NatSize.sub (NatSize.const S L) hb (w := W) (fun _ => by omega) fun v => by have := hb' v; omega
  have h2 := NatSize.add ha h1 (w := W) (fun v => by have := ha' v; omega) fun v => by omega
  have h3 := NatSize.add h2 (NatSize.const S D) (w := W) (fun v => by have := ha' v; omega) fun _ => by omega
  have h4 := NatSize.modNat h3 (NatSize.const S L) (w := W) (v := W) (fun v => by have := ha' v; omega)
    (fun _ => by omega) fun _ => hL
  refine (h4.congr fun v => val_sub_add (a v) (b v) D).mono ?_
  nlinarith

/-- The bits that describe the positions of a set of sites, for the interpreter: the elements of the set,
the coordinates of a base point, and for every index the offset of its site from the base point. -/
abbrev RowBit (L k o : ℕ) := Fin k ⊕ (Bool × Fin L.size) ⊕ (Fin k × Bool × Fin o)

variable {o : ℕ}

/-- The set of indices in a row. -/
def rowSet (φ : RowBit L k o → Bool) : Finset (Fin k) := univ.filter fun j => φ (.inl j) = true

/-- The site of an index in a row. -/
def rowSite (D : ℕ) (φ : RowBit L k o → Bool) (j : Fin k) : Site L :=
  let z : Bool → ZMod L := fun c => ((ofDigits fun i => φ (.inr (.inl (c, i))) : ℕ) : ZMod L) +
    ((ofDigits fun i => φ (.inr (.inr (j, c, i))) : ℕ) : ZMod L) - (D : ZMod L)
  (z false, z true)

/-- The row for the set `g` of sites, with the site of `i₀` as the base point. -/
def rowBits (o D : ℕ) (g : Finset (Fin k)) (i₀ : Fin k) (x : Fin k → Site L) : RowBit L k o → Bool :=
  Sum.elim (fun j => decide (j ∈ g)) (Sum.elim (fun q => ((coordOf q.1 (x i₀)).val).testBit q.2)
    fun q => ((coordOf q.2.1 (x q.1) - coordOf q.2.1 (x i₀) + (D : ZMod L)).val).testBit q.2.2)

omit [NeZero L] in
theorem rowSet_rowBits (D : ℕ) (g : Finset (Fin k)) (i₀ : Fin k) (x : Fin k → Site L) :
    rowSet (rowBits o D g i₀ x) = g := by
  ext j
  rw [rowSet, mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨mem_univ j, decide_eq_true h⟩⟩

omit [NeZero L] in
theorem cyc_coord_le (c : Bool) (y z : Site L) : cyc (coordOf c y - coordOf c z) ≤ Site.dist y z := by
  cases c
  exacts [Nat.le_add_right _ _, Nat.le_add_left _ _]

/-- The row describes the right sites, if they are close to the base point. -/
theorem rowSite_rowBits {D : ℕ} (ho : 2 * D < 2 ^ o) (g : Finset (Fin k)) (i₀ : Fin k) (x : Fin k → Site L)
    {j : Fin k} (hj : Site.dist (x j) (x i₀) ≤ D) : rowSite D (rowBits o D g i₀ x) j = x j := by
  have key (c : Bool) : ((ofDigits fun i => rowBits o D g i₀ x (.inr (.inl (c, i))) : ℕ) : ZMod L) +
      ((ofDigits fun i => rowBits o D g i₀ x (.inr (.inr (j, c, i))) : ℕ) : ZMod L) - (D : ZMod L) =
      coordOf c (x j) := by
    have h1 : (ofDigits fun i => rowBits o D g i₀ x (.inr (.inl (c, i)))) = (coordOf c (x i₀)).val :=
      ofDigits_testBit (a := (coordOf c (x i₀)).val) ((ZMod.val_lt _).trans (Nat.lt_size_self L))
    have h2 : (ofDigits fun i => rowBits o D g i₀ x (.inr (.inr (j, c, i)))) =
        (coordOf c (x j) - coordOf c (x i₀) + (D : ZMod L)).val :=
      ofDigits_testBit (a := (coordOf c (x j) - coordOf c (x i₀) + (D : ZMod L)).val)
        ((val_add_le ((cyc_coord_le c _ _).trans hj)).trans_lt ho)
    rw [h1, h2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  exact Prod.ext (key false) (key true)

/-- The cost of a row. -/
theorem size_rowBits {x : V → Fin k → Site L} (hx : ∀ j c, NatSize S 0 fun v => (coordOf c (x v j)).val)
    {D W : ℕ} (hW : 2 * L + D < 2 ^ W) (g : Finset (Fin k)) (i₀ : Fin k) :
    HasSize S (2 * k * (45 * W ^ 2)) fun v => rowBits o D g i₀ (x v) := by
  have h1 : HasSize S 0 fun (_ : V) (j : Fin k) => decide (j ∈ g) := HasSize.const S _
  have h2 : HasSize S 0 fun v (q : Bool × Fin L.size) => ((coordOf q.1 (x v i₀)).val).testBit q.2 :=
    HasSize.of_mem fun q => ((hx i₀ q.1).bit q.2).mem_wire
  have h3 := HasSize.pi (S := S) (J := Fin k × Bool) (κ := Fin o)
    (F := fun q v i => ((coordOf q.2 (x v q.1) - coordOf q.2 (x v i₀) + (D : ZMod L)).val).testBit i)
    (s := fun _ => 45 * W ^ 2) fun q => (size_offset (hx q.1 q.2) (hx i₀ q.2) hW).wire fun i : Fin o =>
        (i : ℕ)
  have h4 := h1.prod (h2.prod (h3.wire fun q : Fin k × Bool × Fin o => ((q.1, q.2.1), q.2.2)))
  refine (h4.congr fun v q => ?_).mono ?_
  · rcases q with j | ⟨c, i⟩ | ⟨j, c, i⟩ <;> rfl
  · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
    ring_nf
    omega

/-- The cost of the test whether two sites are close to each other. -/
theorem size_near {x : V → Fin k → Site L} (hx : ∀ j c, NatSize S 0 fun v => (coordOf c (x v j)).val)
    {D W : ℕ} (hW : 2 * L + D < 2 ^ W) (hW' : k * L < 2 ^ W) (hk : k < 2 ^ W) :
    HasSize S (k ^ 2 * (240 * W ^ 2)) fun v => Cluster.near D (x v) := by
  have hL : 0 < L := NeZero.pos L
  have hW1 : 1 ≤ W := by
    by_contra h
    have : W = 0 := by omega
    rw [this, pow_zero] at hW
    omega
  -- the distance of two coordinates on the cycle
  have h1 (i j : Fin k) (c : Bool) : NatSize S (2 * (45 * W ^ 2) + 16 * W) fun v =>
      cyc (coordOf c (x v i) - coordOf c (x v j)) := by
    have h2 : NatSize S (45 * W ^ 2) fun v => (coordOf c (x v i) - coordOf c (x v j)).val :=
      (size_offset (hx i c) (hx j c) (D := 0) (by omega)).congr fun v => by rw [Nat.cast_zero, add_zero]
    have hlt (v : V) := ZMod.val_lt (coordOf c (x v i) - coordOf c (x v j))
    have h3 := NatSize.sub (NatSize.const S L) h2 (w := W) (fun _ => by omega) fun v => by
      have := hlt v
      omega
    have h4 := NatSize.min h2 h3 (w := W) (fun v => by have := hlt v; omega) fun v => by omega
    refine (h4.congr fun v => ?_).mono (by ring_nf; omega)
    rw [cyc, ZMod.valMinAbs_natAbs_eq_min]
  have h5 (q : Fin k × Fin k) : BitSize S (240 * W ^ 2) fun v => Cluster.near D (x v) q := by
    have hd (v : V) : Site.dist (x v q.1) (x v q.2) ≤ L := Site.dist_le _ _
    have h6 : NatSize S (2 * (2 * (45 * W ^ 2) + 16 * W) + 5 * W) fun v => Site.dist (x v q.1) (x v q.2) := by
      refine (NatSize.add (h1 q.1 q.2 false) (h1 q.1 q.2 true) (w := W) (fun v => ?_) fun v => ?_).mono
          (by ring_nf; omega)
      · have h7 : cyc (coordOf false (x v q.1) - coordOf false (x v q.2)) ≤ L :=
          (cyc_coord_le false _ _).trans (hd v)
        omega
      · have h7 : cyc (coordOf true (x v q.1) - coordOf true (x v q.2)) ≤ L :=
          (cyc_coord_le true _ _).trans (hd v)
        omega
    have h7 := NatSize.mul (NatSize.const S k) h6 (w := W) (v := W) (fun _ => hk) fun v => by
      have := hd v
      omega
    have h8 := NatSize.le h7 (NatSize.const S D) (w := W)
      (fun v => (Nat.mul_le_mul_left k (hd v)).trans_lt hW') fun _ => by omega
    refine BitSize.mono h8 ?_
    nlinarith
  have h6 := HasSize.of_bits (S := S) (F := fun v => Cluster.near D (x v)) (s := fun _ => 240 * W ^ 2) h5
  refine h6.mono (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

end Positions

end LocalExpectations
