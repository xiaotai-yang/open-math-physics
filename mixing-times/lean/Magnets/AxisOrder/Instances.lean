import Magnets.AxisOrder.Contacts
import Magnets.AxisOrder.Suppression

/-! # The XXZ and transverse Ising models satisfy the comparison assumptions -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

variable (W : Walsh Λ) {κ : Type} [DecidableEq κ] {J' : Finset κ}
  {f : κ → Region d} {T : κ → Op (Bits Λ)}

def build (h : Short 1 E) (l : Light J' f)
    (j : ∀ i ∈ J', Bright W.toFrame (T i))
    (k : ∀ i ∈ J', ∀ {X}, Bright W.toFrame X → tr (T i*X) ≤ 4 * tr X)
    (b : ∀ I ⊆ E, ∀ i ∈ J', (∀ e ∈ I, Disjoint (ends e) (f i)) →
      Commute (mask Λ I) (T i)) :
    Model W.toFrame E J' (budget d) where
  pin := pin Λ
  jump := T
  mask := mask Λ
  near e := contacts J' f (ends e)
  pin_ok := fun _ _ => bond_ok W _ _
  jump_ok := j
  pin_lower := fun _ _ => bond_lower W _ _
  jump_upper := k
  mask_ok := fun _ _ => mask_le _ _
  mono := fun _ _ _ b => mask_mono _ b
  killed := fun _ _ _ v => mask_kill _ v
  fixed := fun _ _ _ _ => mask_pin _ _ _
  far I m i r v := b I m i r fun e u => Classical.byContradiction fun t =>
    v e u (mem_filter.mpr ⟨r,t⟩)
  faces := fun i _ => l.near (ends_card i)
  sites i r := by
    refine le_trans (card_le_card ?_) ((edge_light h).near (l.1 i r))
    intro e m
    obtain ⟨y,z⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨y,fun d => (mem_filter.mp z).2 d.symm⟩

lemma apart_flip (a : Internal Λ E) (x : Site d) (b : x ∈ Λ)
    (v : ∀ e ∈ E, x ∉ ends e) : Commute (mask Λ E) (X (pt Λ x)) :=
  mask_X a (by rw [pt_val b]; exact v)

def ising (a : Internal Λ E) (h : Short 1 E) : Model W.toFrame E Λ (budget d) :=
  build W (T:=fun x => reset (pt Λ x)) h (point_light Λ)
    (fun _ _ => reset_ok W _) (fun _ _ => reset_upper W _) fun _ m x r v =>
      (Commute.one_right _).add_right (apart_flip (fun e j => a e (m j)) x r
        fun e n i => disjoint_left.mp (v e n) i (mem_singleton_self _))

def cross (Λ : Region d) [Nonempty Λ] (e : Edge d) :=
  perm (pt Λ e.1) (pt Λ e.2)

lemma unequal (p : e ∈ axial Λ) : pt Λ e.1 ≠ pt Λ e.2 := by
  intro t
  have v := congrArg Subtype.val t
  rw [pt_val (mem_axial.mp p).1.1,pt_val (mem_axial.mp p).1.2] at v
  exact axial_ne p v

lemma apart_cross (a : Internal Λ E) (p : e ∈ axial Λ)
    (v : ∀ i ∈ E, Disjoint (ends i) (ends e)) : Commute (mask Λ E) (cross Λ e) := by
  have x₀ := apart_flip a e.1 (mem_axial.mp p).1.1 fun i r u => disjoint_left.mp
    (v i r) u (left_in _)
  have x₁ := apart_flip a e.2 (mem_axial.mp p).1.2 fun i r u => disjoint_left.mp
    (v i r) u (right_in _)
  rw [cross,perm_formula (unequal p)]
  exact (mask_pin Λ E e).add_right ((x₀.mul_right x₁).mul_right
    ((Commute.one_right _).sub_right ((mask_Z E _).mul_right (mask_Z E _))))

omit [Nonempty Λ] in
lemma sub_internal (a : E ⊆ axial Λ) : Internal Λ E :=
  fun e m => axial_internal Λ e (a m)

omit [Nonempty Λ] in
lemma sub_short (a : E ⊆ axial Λ) : Short 1 E :=
  fun e m => axial_short Λ e (a m)

def xxz (a : E ⊆ axial Λ) : Model W.toFrame E E (budget d) :=
  build W (T:=cross Λ) (sub_short a) (edge_light (sub_short a))
    (fun _ m => perm_ok W (unequal (a m))) (fun _ m => perm_upper W (unequal (a m)))
      fun _ k _ m => apart_cross (sub_internal (k.trans a)) (a m)

end AxisOrder
end Magnets
