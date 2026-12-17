import Gibbs.Open3.Isolated
import Gibbs.Open3.ShortSplit

/-! # Realization and the two copying laws for soft pins -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing Gibbs.Gauge
open scoped Classical symmDiff
namespace Gibbs.Open3
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r k : ℕ} {W V U : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y P : Region d} {s t : Bits Λ}
open Gibbs.Polymer Gibbs.Dilute

def Solvable (V : Box d) (I : Finset (Fin d)) (Λ : Region d) :=
  ∀ C ⊆ Λ, C.Nonempty → Small C (50*C.card) →
    ∀ f, Typed V I 2 f → Forms.diff V I f = 0 →
      (∀ x, f x ≠ 0 → x ∈ hood Λ C 1) →
    ∃ g, Typed V I 1 g ∧ Forms.diff V I g = f ∧
      ∀ x, g x ≠ 0 → x ∈ hood Λ C (120*C.card)

/-- Either solve on the whole cut, or extend by zero past banned faces
and solve with compact support. -/
lemma Sealed.solvable {w : ℕ} {b : Bans d} (v : Sealed V (box b x w) I)
    (e : Retracts V I) (h : I.card = 3) (p : Holds V (cube x w)) :
    Solvable V I (cube x w) := by
  intro C l o y f q t v'
  have j := card_pos.mpr o
  obtain ⟨z,i⟩ := o
  by_cases r : w ≤ 120*C.card
  · obtain ⟨g,u,k⟩ := e.exactness q t
    exact ⟨g,u,k,fun a b => mem_hood.mpr ⟨p _ (u _ b).1,z,i,
      (cube_small _ _ _ (l i) _ (p _ (u _ b).1)).mono r⟩⟩
  have d : InBall z (50*C.card+1) f := by
    intro a m
    obtain ⟨_,b,w,k⟩ := mem_hood.mp (v' a m)
    exact (y _ i _ w).trans k
  obtain ⟨g,u,k,m⟩ := v.compact q t h (long_box (by omega)) d
  exact ⟨g,u,m,fun a b => mem_hood.mpr ⟨p _ (u _ b).1,z,i,(k _ b).mono (by omega)⟩⟩

namespace Pins
variable (p : Pins W V I P Λ)
include p

lemma fill (v : Solvable V I Λ) (l : C ⊆ Λ) (o : C.Nonempty)
    (y : Small C (50*C.card)) (e : (soft W I P Λ).read s ∩ hood Λ C 50 ⊆ C) :
    ∃ t, (soft W I P Λ).read t = (soft W I P Λ).read s ∩ C ∧
      Lives (hood Λ C (120*C.card)) t := by
  let w := s ⊻ maskSpins C s
  obtain ⟨g,u,k,m⟩ := v C l o y _ ((flux_typed V I w).limit (· ∈ hood Λ C 1))
    (Gauge.closed p.holds_rel (by decide : 2 ≤ 2) (p.isolated e)) (fun _ j => (lim_use j).1)
  let t := write V I g (Parity.zeros Λ)
  refine ⟨t ⊻ maskSpins C s,p.restore e ?_,?_⟩
  · ext x
    rw [p.written u (fun x _ => spins_zero _ x),k,mem_inter,read_flux p.holds_rel]
    by_cases i : x ∈ hood Λ C 1 <;> simp [w,limit,i]
  · have b : Lives (hood Λ C (120*C.card)) t := living (fun _ _ => rfl) m
    intro x i
    rw [at_add,b x i,maskSpins,if_neg (fun h => i (sub_hood l h)),Bool.false_xor]

lemma realized (v : Solvable V I Λ) (i : C ∈ parts (grid id 50) ((soft W I P Λ).read s)) :
    Realized (soft W I P Λ) 120 C := by
  obtain ⟨l,q,h⟩ := mem_parts.mp i
  have y : C ⊆ Λ := l.trans ((soft W I P Λ).sub s |>.trans (soft W I P Λ).inside)
  have e : (soft W I P Λ).read s ∩ hood Λ C 50 ⊆ C := by
    intro x j
    obtain ⟨a,b⟩ := mem_inter.mp j
    obtain ⟨_,t,w,k⟩ := mem_hood.mp b
    exact q t w x a k
  obtain ⟨t,u,d⟩ := p.fill v y h.1 (fun _ a _ b => Polymer.width h a b) e
  rw [inter_eq_right.mpr l] at u
  exact ⟨t,u,d⟩

lemma potential (v : Forms.Sub U V) (u : Single U I)
    (i : ∀ x, Active U x → x ∈ hood Λ C k)
    (e : Disjoint ((soft W I P Λ).read s) (hood Λ C (k+1))) :
    ∃ g, Typed V I 0 g ∧ ∀ x, Active U x → Forms.diff V I g x = input V I s x := by
  apply local_potential (input_typed V I s) v u
  intro x l
  change flux V I s x = 0
  rw [← p.same_flux (fun _ w m => p.pin_zero m (fun j =>
    disjoint_left.mp e j (hood_comp (i _ l) w (p.pins m))))]
  exact Classical.byContradiction fun j => disjoint_left.mp e (p.read.mpr (Or.inl j))
    (hood_mono (by omega) (i _ l))

lemma copy (h : z ∈ C) (y : Small C a) (q : Single (cap V z (a+2+1)) I)
    (e : Disjoint ((soft W I P Λ).read s) (hood Λ C (a+2+1+1))) :
    ∃ t, (soft W I P Λ).read t = ∅ ∧ Match (hood Λ C 2) t s ∧ Lives (hood Λ C 6) t := by
  obtain ⟨f,v,b⟩ := p.potential (sub_cap _ _ _) q
    (fun _ w => mem_hood.mpr ⟨p.holds_rel _ ((sub_cap _ _ _).active w),z,h,cap_inside w⟩) e
  obtain ⟨t,u,m,g⟩ := p.copy_flat (X := hood Λ C 2) v
    (fun _ i l => p.pin_zero l (fun j => disjoint_left.mp e j (hood_mono (by omega) i)))
    (fun _ i w => b _ (inner_cap y h i w.1))
  exact ⟨t,u,m,fun _ i => g _ (fun j => i (hood_mono (by decide : 2+2 ≤ 6)
    (hood_join (Subset.refl _) j)))⟩

lemma copies (u : ∀ z, ∀ r ≤ 50*n+3, Single (cap V z r) I) :
    Copies (soft W I P Λ) Λ 2 6 50 120 n := by
  intro C _ _ o y h _ s e
  have v := card_pos.mpr o
  obtain ⟨z,i⟩ := o
  exact p.copy i y (u _ _ (by omega)) (e.mono_right (hood_mono (by omega)))

end Pins
end Gibbs.Open3
