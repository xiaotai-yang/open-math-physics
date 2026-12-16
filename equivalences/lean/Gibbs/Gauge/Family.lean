import Gibbs.Gauge.Energy
import Gibbs.Bicolor.Family

/-! # Open boxes and boxes with two constrained faces -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {b : Bans d} {w : ℕ} {K : ℝ}

def plain (_ : ℕ) : Bans d := fun _ _ => False
def plates (i : Fin d) (w : ℕ) : Bans d := fun j t => j = i ∧ (t = 0 ∨ t = w)

lemma plain_single (w : ℕ) : Single (box (plain w) x a) I :=
  fun _ _ => ⟨0,fun _ _ h => h.elim⟩

lemma plain_sparse (w a : ℕ) : Sparse (plain (d := d) w) a :=
  fun _ _ _ h => h.elim

lemma plates_sparse (i : Fin d) (q : cube y a ⊆ cube z w) :
    Sparse (plates i w) a := by
  have g := box_sub q (plates i w)
  have l := g.low i
  have h := g.high i
  dsimp [box] at l h
  rintro j v u ⟨_,f⟩ ⟨_,p⟩ t
  omega

def sample (b : ℕ → Bans d) (I : Finset (Fin d)) (K : ℝ) (w : ℕ) : Sample d :=
  ⟨cube 0 w,⟨0,w,rfl⟩,table (b w) 0 w I K,hermitian⟩
def family (b : ℕ → Bans d) (I : Finset (Fin d)) (K : ℝ) : Family d :=
  Set.range (sample b I K)

theorem regular (h : 0 ≤ K) (b : ℕ → Bans d) (I : Finset (Fin d)) :
    Regular (family b I K) := by
  refine ⟨2,bound d K,mul_nonneg (Nat.cast_nonneg _) h,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact bounded
  · rintro _ ⟨w,rfl⟩
    exact incident h

lemma on_cut {b : ℕ → Bans d} {T : Sample d}
    (t : T ∈ localize (family b I K)) :
    ∃ w y a, cube y a ⊆ cube 0 w ∧ T.sites = cube y a ∧ T.D = table (b w) 0 w I K := by
  obtain ⟨_,⟨w,rfl⟩,u,h⟩ := t
  obtain ⟨y,a,l⟩ := T.cube
  rw [l] at u
  exact ⟨w,y,a,u,l,h⟩

theorem all_open (p : Polymer.Scale d 50 480) (l : I.card = 3)
    (h : 0 ≤ K) (v : Real.exp (-K) ≤ p.q) :
    Robust (localize (family plain I K)) := by
  refine Bicolor.robust (g := bound d K) (k := 2) (Real.exp_pos _) p
    (by decide) (by decide) v ?_
  intro T t
  obtain ⟨w,y,a,u,g,j⟩ := on_cut t
  rw [g,j]
  exact ⟨base ⟨_,_,rfl⟩ h,_,priced u,strong l (plain_sparse _ _) (plain_single _)⟩

theorem both_plates (i : Fin d) (p : Polymer.Scale d 50 480) (l : I.card = 3)
    (h : 0 ≤ K) (v : Real.exp (-K)*2 ≤ p.q) :
    ZeroFree (localize (family (plates i) I K)) := by
  refine Bicolor.zeros (g := bound d K) (k := 2) (Real.exp_pos _) p
    (by decide) (by decide) v ?_
  intro T t
  obtain ⟨w,y,a,u,g,j⟩ := on_cut t
  rw [g,j]
  exact ⟨base ⟨_,_,rfl⟩ h,_,priced u,weak l (plates_sparse i u)⟩


end Gibbs.Gauge
