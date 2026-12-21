import ThermalSeparability.Powers.Charge

/-! Each physical cut holds one weight. It can be a single factor on
either of two supports, or a consecutive pair splitting that weight. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {P Q : Site A} {ρ : State A} {S T : Plan A} {t w : ℝ} {z : ℂ}

def Site.Outside (P : Site A) (Y : Op A) := ∀ M, Commute Y (P.inc M)

theorem Site.Outside.mono (h : P.Outside Y) (k : Q.Before P) : Q.Outside Y := by
  intro M
  obtain ⟨N,e⟩ := k M
  rw [←e]
  exact h N

theorem turn_outside (h : P.Outside Y) (hp : ρ.Faithful) (z : ℂ) :
    turn P ρ z Y = Y := by
  rw [turn,Matrix.mul_assoc,(show Commute Y (liftPower P ρ z) from h _).eq,
    ← Matrix.mul_assoc,lp_mul,neg_add_cancel,lp_zero hp,one_mul]

theorem spin_outside (h : ∀ s ∈ S, s.D.Outside Y) (hp : ρ.Faithful) :
    spin ρ t w z S Y = Y := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    rw [spin,turn_outside (h s List.mem_cons_self) hp,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

structure Cut (A : Type) [Fintype A] [DecidableEq A] where
  small : Site A
  big : Site A
  sub : small.Before big

variable {D : Cut A} {L : List (Cut A)}

inductive Tile (D : Cut A) (t w : ℝ) : Plan A → Prop where
  | single {s : Slot A} (l : D.small.Before s.D) (r : s.D.Before D.big)
      (eq : s.u t = w) : Tile D t w [s]
  | double {s r : Slot A} (l : s.D = D.small) (g : r.D = D.big)
      (a : 0 ≤ s.u t) (b : 0 ≤ r.u t) (eq : s.u t + r.u t = w) : Tile D t w [s,r]

inductive Layout (t w : ℝ) : List (Cut A) → Plan A → Prop where
  | nil : Layout t w [] []
  | cons {D : Cut A} {L : List (Cut A)} {S T : Plan A}
      (tile : Tile D t w S) (tail : Layout t w L T) : Layout t w (D::L) (S++T)

theorem Tile.between (h : Tile D t w S) {s : Slot A} (hs : s ∈ S) :
    D.small.Before s.D ∧ s.D.Before D.big := by
  cases h with
  | single l r _ => rw [List.mem_singleton] at hs;subst s;exact ⟨l,r⟩
  | double l r _ _ _ =>
    rcases List.mem_cons.mp hs with e|e
    · rw [e,l]; exact ⟨Site.Before.refl _,D.sub⟩
    rw [List.mem_singleton] at e
    rw [e,r]; exact ⟨D.sub,Site.Before.refl _⟩

theorem Layout.locate (h : Layout t w L S) {s : Slot A} (hs : s ∈ S) :
    ∃ D ∈ L, D.small.Before s.D ∧ s.D.Before D.big := by
  induction h with
  | nil => simp at hs
  | @cons D L S T k _ ih =>
    rcases List.mem_append.mp hs with e|e
    · exact ⟨D,List.mem_cons_self,k.between e⟩
    obtain ⟨C,hc,g⟩ := ih e
    exact ⟨C,List.mem_cons_of_mem _ hc,g⟩

theorem Tile.outside (h : Tile D t w S) (hp : ρ.Faithful) (k : D.big.Outside X) :
    spin ρ t w z S X = X :=
  spin_outside (fun _ hs => k.mono (h.between hs).2) hp

theorem Tile.inside (h : Tile D t w S) (k : D.small.Contains X) {s : Slot A} (hs : s ∈ S) :
    s.D.Contains X := k.mono (h.between hs).1

theorem Tile.pair (h : Tile D t w S) (hp : ρ.Faithful) (hw : 0 < w)
    (hz : 0 ≤ z.re) (hz' : z.re ≤ 1/2) (m : D.small.Contains X) (n : D.big.Outside Y)
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖ρ.mean (spin ρ t w z S (X*Y))‖ ≤ 1 := by
  cases h with
  | @single s l r e =>
    have k := two_powers hp (Site.Before.refl s.D) (m.mono l) hx hy
      zero_le_one (le_refl (0:ℝ)) (add_zero _) hz hz'
    rw [Powers.pair,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,turn_zero hp] at k
    rw [spin,spin,e,div_self hw.ne',Complex.ofReal_one,one_mul,turn_mul hp,
      turn_outside (n.mono r) hp]
    exact k
  | @double s r l g a b e =>
    rw [spin,spin,spin,l,g,turn_mul hp,turn_outside (n.mono D.sub) hp,
      turn_mul hp,turn_outside n hp]
    exact two_powers hp D.sub m hx hy (div_nonneg a hw.le) (div_nonneg b hw.le)
      (by rw [←add_div,e,div_self hw.ne']) hz hz'

end ThermalSeparability.Powers
