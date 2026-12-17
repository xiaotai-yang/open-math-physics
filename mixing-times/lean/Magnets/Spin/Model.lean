import Magnets.Spin.Exchange

/-!
# Hamiltonians on open boxes
The interaction tables store the dimensionless Hamiltonian βH. The exchange
unit is σ/2 for isotropic exchange and σ for XXZ and transverse Ising.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {β K u₀ h : ℝ}

def magnet (q : IsCube Λ) (E : Finset (Edge d)) (w : Coupling d) (h : ℝ) : Sample d :=
  ⟨Λ,q,exchange E w + field Λ h, (exchange_herm E w).add (field_herm _ _)⟩

lemma magnet_range (q : IsCube Λ) (p : Short R E) (w : Coupling d) (h : ℝ) :
    RangeOn Λ (magnet q E w h).D R := by
  have g := (exchange_range (Λ := Λ) p w).add (field_range Λ h R)
  rwa [max_self] at g

lemma magnet_cost (q : IsCube Λ) (p : Short R E) {w : Coupling d} (b : 0 ≤ J)
    (g : ∀ e ∈ E, ∀ a, |w e a| ≤ J) (h : ℝ) :
    Incident Λ (magnet q E w h).D (strength d R J + |h|) :=
  (exchange_cost p b g).add (field_cost Λ h)

def box (d n : ℕ) : Region d := cube 0 n
lemma box_cube (d n : ℕ) : IsCube (box d n) := ⟨0,n,rfl⟩
lemma box_size (d n : ℕ) : (box d n).card = (n+1)^d := cube_card _ _

def isotropic (β : ℝ) (j : Edge d → ℝ) : Coupling d := fun e _ => β*j e/4

def heisenberg (q : IsCube Λ) (E : Finset (Edge d)) (β : ℝ) (j : Edge d → ℝ) :=
  magnet q E (isotropic β j) 0

def sign (s : Site d → Bool) (x : Site d) : ℝ := if s x then -1 else 1

def signed (s : Site d → Bool) (a : Edge d → ℝ) (e : Edge d) :=
  -a e * sign s e.1 * sign s e.2

lemma signed_abs (s : Site d → Bool) {a : Edge d → ℝ} (h : 0 ≤ a e) :
    |signed s a e| = a e := by
  simp only [signed,sign,abs_mul,abs_neg,abs_of_nonneg h]
  split_ifs <;> simp

/-- Allow arbitrary missing edges and inhomogeneous signs and strengths.
At most one orientation is used on each pair. -/
def unfrustrated (d R : ℕ) (β J : ℝ) : Family d :=
  {S | ∃ (Λ : Region d) (q : IsCube Λ) (E : Finset (Edge d)) (s : Site d → Bool)
    (a : Edge d → ℝ), Internal Λ E ∧ Short R E ∧ (∀ e ∈ E, e.swap ∉ E) ∧
    (∀ e ∈ E, a e ∈ Set.Icc 0 J) ∧ S = heisenberg q E β (signed s a)}

lemma unfrustrated_bounds (d R : ℕ) (p : 0 ≤ β) (j : 0 ≤ J) :
    Bounds (unfrustrated d R β J) R (strength d R (β*J/4)) := by
  refine ⟨by unfold strength; positivity,?_,?_⟩
  · rintro S ⟨Λ,q,E,s,a,_,r,_,_,rfl⟩
    exact magnet_range q r _ _
  · rintro S ⟨Λ,q,E,s,a,_,r,_,b,rfl⟩
    have g (e) (m : e ∈ E) (i) : |isotropic β (signed s a) e i| ≤ β*J/4 := by
      rw [isotropic,abs_div,abs_mul,signed_abs s (b e m).1,abs_of_nonneg p,
        abs_of_pos (by norm_num : (0:ℝ) < 4)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b e m).2 p) (by norm_num)
    simpa only [abs_zero,add_zero] using
      magnet_cost q r (by positivity : 0 ≤ β*J/4) g 0

lemma unfrustrated_regular (d R : ℕ) (p : 0 ≤ β) (j : 0 ≤ J) :
    Regular (unfrustrated d R β J) := ⟨_,_,unfrustrated_bounds d R p j⟩

inductive Anisotropy
  | xxz
  | ising
deriving DecidableEq, Fintype

def anisotropic (K u : ℝ) : Coupling d := fun _ a => if a = 2 then -K else -u

/-- K and g here are β times the physical couplings.
For XXZ, g = βu. For Ising, g = β times the strength of the transverse field. -/
def easyAxis (q : IsCube Λ) (E : Finset (Edge d)) (m : Anisotropy) (K g : ℝ) :=
  match m with
  | .xxz => magnet q E (anisotropic K g) 0
  | .ising => magnet q E (anisotropic K 0) (-g)

end Magnets
