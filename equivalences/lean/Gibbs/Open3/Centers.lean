import Gibbs.Open3.Observed
import Gibbs.Open3.Physical

/-!
# A uniform neighbourhood of real centers

The fixed transverse term and small onsite changes of the real coefficients
are covered simultaneously. The perturbation of range r has its own radius.
-/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

variable {r : ℕ} {E : Region d} {ε ρ : ℝ}
variable {S U : Slab d} {T : ℕ} {P C : Region d} {c : Scales d} {β : ℂ}
namespace Slab

def centers (c : Scales d) (ε : ℝ) : Family d :=
  {L | ∃ (S : Slab d) (n : ℕ) (C : Region d) (W : Interaction d),
    Instance c.e c.α S n C ∧ HermitianOn S.sites W ∧
    RangeOn S.sites W 0 ∧ Incident S.sites W (2*ε) ∧
    L.sites = S.sites ∧ L.D = S.potential (S.family C) c 0 0 + W}

lemma centers_bounds (h : 0 < ε) : Bounds (centers c ε) 2 (limitCost c + 2*ε) := by
  refine ⟨add_nonneg (limitCost_pos _).le (by positivity),?_,?_⟩
  · rintro L ⟨S,n,C,W,_,_,k,_,i,j⟩
    rw [i,j]
    exact radius.add k
  rintro L ⟨S,n,C,W,_,_,_,k,i,j⟩
  rw [i,j]
  exact (incident (by simp) (allowed_zero c)).add k

lemma centers_local {P₀ : Sample d} (h : P₀ ∈ localize (centers c ε)) :
    ∃ (S : Slab d) (n : ℕ) (C : Region d) (W : Interaction d),
    Instance c.e c.α S n C ∧ HermitianOn P₀.sites W ∧
    RangeOn P₀.sites W 0 ∧ Incident P₀.sites W (2*ε) ∧
    P₀.sites ⊆ S.sites ∧ P₀.D = S.potential (S.family C) c 0 0 + W := by
  obtain ⟨L,⟨S,n,C,W,v,f,k,l,i,j⟩,s,t⟩ := h
  rw [i] at s
  exact ⟨S,n,C,W,v,f.restrict s,k.restrict s,l.restrict s,s,t.trans j⟩

theorem centers_robust (a : Steady d (limitCost c) (density c) ε) :
    Robust (localize (centers c ε)) := by
  intro r
  obtain ⟨ρ,h,g⟩ := a.vary r
  let b := Bath.radius c.e.T
  have p := prefactor_pos b
  refine ⟨ρ,h,prefactor b,decay b,p,decay_pos b,?_⟩
  rintro _ ⟨L,i,V,f,k,l,rfl⟩ X Y x y u v m t M N
  obtain ⟨S,n,C,W,z,o,j,q,s,e⟩ := centers_local i
  obtain ⟨Λ,⟨y₀,w,rfl⟩,D,hD⟩ := L
  let U : Slab d := ⟨S.F,S.m,y₀,w⟩
  have cut : Within U S := ⟨rfl,rfl,s⟩
  let L : Sample d := ⟨U.sites,U.cube_sites,D,hD⟩
  have eq : (L.change V f).energy.mat =
      total U.sites (S.potential (S.family C) c 0 0) + total U.sites (W+V) := by
    rw [Sample.change_energy,Sample.energy_mat]
    change total U.sites D + total U.sites V = _
    change D = _ at e
    rw [e,total_add,total_add,add_assoc]
  obtain ⟨G,O⟩ := observe_cut z cut g o j q f k l eq
  have le := O.covariance_estimate z cut x y u v t (Supported.of_local x M) (Supported.of_local y N)
  exact le.trans (mul_le_mul (mul_le_mul_of_nonneg_left (localOp_norm _ _) (by positivity))
    (localOp_norm _ _) (norm_nonneg _) (by positivity))

theorem protected_family {G : Family d} (a : Steady d (limitCost c) (density c) ε)
    (i : G ⊆ centers c ε) : Regular G ∧ Robust (localize G) := by
  have b := centers_bounds (c := c) a.pos
  exact ⟨⟨_,_,b.nonneg,fun _ j => b.range _ (i j),fun _ j => b.incident _ (i j)⟩,
    (centers_robust a).weaken (localize_mono i)⟩

end Slab
end Gibbs.Open3
