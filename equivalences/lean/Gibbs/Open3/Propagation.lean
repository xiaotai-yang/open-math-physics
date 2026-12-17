import Gibbs.Open3.Plaquette
import Gibbs.Open3.Retune

/-! # The full slab energy and its unchanged propagation under field tuning -/
noncomputable section
open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator
namespace Gibbs.Open3
variable {d n R : ℕ} {Λ E U : Region d} {x y : Λ} {s t : Bits Λ}
  {A B H M N : Op (Bits Λ)} {v : Bits Λ → ℂ} {u : ℂ}
namespace Propagation
variable {i : Fin d} {l : ℤ} {ε : ℝ}
open Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge
open Gibbs.Open3.Slab
variable {W : Box d} {I : Finset (Fin d)} {p q : Site d} {j : Fin d} {c : ℂ}
  {f g : Bits Λ → ℂ}

variable {S : Slab d} {T m : ℕ} {C : Region d} {g₀ : Scales d} {b r : ℝ}
  {a₀ a₁ : S.sites}

def pinsCost (S : Slab d) (s : Bits S.sites) : ℂ :=
  ((seen (S.pins S.edges) live s).card:ℂ) +
  (seen (S.face S.edges ∩ (S.sites ∩ S.caps S.edges)) live s).card

lemma violations_eq (S : Slab d) (s : Bits S.sites) :
    (S.violations S.edges s:ℂ) = walls S.grid S.dirs s + pinsCost S s := by
  have h := full S
  rw [violations,h.two_faces,← seen_inter,h.all_read,card_union_of_disjoint (h.free_of_pins s),
    Nat.cast_add,Nat.cast_add,walls_eq,pinsCost,add_assoc]

def residual (S : Slab d) (C : Region d) (g : Scales d) (b r : ℝ) (s : Bits S.sites) :=
  (g.e.K:ℂ) * pinsCost S s +
    ((r:ℂ)-g.coupling 0) * moment (S.family C) s + (b:ℂ)*moment (S.side S.edges) s

def diagonalPart (S : Slab d) (C : Region d) (g : Scales d) (b r : ℝ) (s : Bits S.sites) :=
  (g.e.K:ℂ) * walls S.grid S.dirs s + residual S C g b r s

lemma residual_local : Onsite i (residual S C g₀ b r) :=
  ((((onsite_count _).add (onsite_count _)).scale _).add ((onsite_moment _).scale _)).add
    ((onsite_moment _).scale _)

lemma diagonal_short : Limited i (diagonalPart S C g₀ b r) :=
  (walls_short.scale _).plus residual_local

lemma diagonal_coupled (k : Link S.grid S.dirs i p a₀ a₁) :
    Coupled i (diagonalPart S C g₀ b r) a₀ a₁ :=
  (k.coupled.scale (Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le g₀.e.Kpos).ne')).plus residual_local (by rw [k.reach];omega)

theorem tuned_energy (h : Layout S T n C) (g : Scales d) (ε b r : ℝ) :
    (S.tuned C g ε b r).energy.mat = diagonal (diagonalPart S C g b r) +
      total S.sites (transverse S.edges ε) := by
  unfold Slab.tuned adjustFields
  rw [Sample.change_energy,Sample.change_energy,Sample.energy_mat]
  change total S.sites (S.system C g ε) + total S.sites (constantZ (S.side S.edges) b) +
    total S.sites (constantZ (S.family C) r) = _
  rw [system,total_add,h.potential_eq,constantZ,constantZ,const_z,const_z,
    inter_eq_left.mpr (h.boundary.trans S.edges_inside),inter_eq_left.mpr h.path_sites,
    add_right_comm _ (total S.sites (transverse S.edges ε)),
    add_right_comm _ (total S.sites (transverse S.edges ε)),diagonal_add,diagonal_add]
  congr 2
  funext s
  simp only [value,violations_eq,diagonalPart,residual]
  ring

theorem tuned_form (h : Layout S T n C) (g : Scales d) (z : 0 < ε) (b r : ℝ) :
    TransverseForm (S.tuned C g ε b r).energy.mat S.edges S.F.i
      (diagonalPart S C g b r) ε :=
  ⟨tuned_energy h g ε b r,S.edges_inside,z,diagonal_short⟩

lemma no_change_fields (S : Slab d) (C : Region d) (g : Scales d) (ε : ℝ) :
    S.tuned C g ε 0 0 = S.sample C g ε := by
  simp [tuned,adjustFields,Sample.change,field,Assembly.make,Assembly.single]

end Propagation
end Gibbs.Open3
