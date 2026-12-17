import Gibbs.Open3.Witness
import Gibbs.Open3.Strip
import Gibbs.Open3.Centers

/-! # Putting the real part of the zero into the unperturbed sample -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Open3
variable {d n : ℕ} {Λ E P : Region d} {S₀ : Sample d} {J : ℝ} {x : Site d}
  {c : Site d → ℂ} {w : ℂ} {t m b r ε : ℝ} {z : ℂ} {P₀ : Paths d}
variable {S : Slab d} {T : ℕ} {C : Region d} {g : Scales d}

lemma Paths.adjusted (u : P₀.edges ⊆ S₀.sites) (h : (r:ℂ) + w = pathChange t m z) (b : ℝ) :
    P₀.Z S₀ t m z b =
      partition ((adjustFields S₀ P₀.layer P₀.paths b r).energy.mat +
        total (adjustFields S₀ P₀.layer P₀.paths b r).sites (field P₀.paths 2 (fun _ => w))) := by
  rw [Paths.Z,P₀.shift u,adjustFields,Sample.change_energy,Sample.change_energy]
  change partition _ = partition (S₀.energy.mat + total S₀.sites (field P₀.layer 2 (fun _ => (b:ℂ))) +
    total S₀.sites (field P₀.paths 2 (fun _ => (r:ℂ))) + total S₀.sites (field P₀.paths 2 (fun _ => w)))
  rw [const_z,const_z,const_z,inter_eq_left.mpr (P₀.layer_sub.trans u),
    inter_eq_left.mpr (P₀.paths_sub.trans u),add_assoc,add_assoc,diagonal_add,diagonal_add]
  congr 3
  funext s
  rw [← add_mul,h,pathChange]
  ring

namespace Slab

def tuned (S : Slab d) (C : Region d) (g : Scales d) (ε b r : ℝ) :=
  adjustFields (S.sample C g ε) (S.side S.edges) (S.family C) b r

def constantZ (P : Region d) (b : ℝ) := field P 2 (fun _ => (b:ℂ))

lemma costZ (h : |b| ≤ J) : Incident Λ (constantZ P b) J :=
  field_incident ((abs_nonneg _).trans h) (fun _ _ => by simpa using h)

lemma tuned_mem (v : Instance g.e g.α S n C) (p : 0 < ε) (i : |b| ≤ ε/2) (j : |r| ≤ ε/2) :
    S.tuned C g ε b r ∈ centers g ε := by
  let W := transverse S.edges ε + constantZ (S.side S.edges) b + constantZ (S.family C) r
  have h : HermitianOn S.sites W :=
    ((transverse_herm _ _).add (field_real _)).add (field_real _)
  have k : RangeOn S.sites W 0 := (field_range.add field_range).add field_range
  have q : Incident S.sites W (2*ε) := by
    rw [show 2*ε = ε+ε/2+ε/2 by ring]
    exact ((transverse_incident p.le).add (costZ i)).add (costZ j)
  refine ⟨S,n,C,W,v,h,k,q,rfl,?_⟩
  change S.system C g ε + constantZ (S.side S.edges) b + constantZ (S.family C) r = _
  simp only [W,system,add_assoc]

namespace Instance
variable (v : Instance g.e g.α S n C) (a : Steady d (limitCost g) (density g) ε)
include v

lemma witness (p : 0 < ε) (h : (r:ℂ)+w = pathChange g.t S.m z)
    (y : v.layout.paths.Z (S.sample C g ε) g.t S.m z b = 0) :
    Witness (S.tuned C g ε b r) (S.family C) w := by
  rw [v.layout.paths.adjusted (v.layout.trans (c := g) p).1 h] at y
  exact Witness.of_zero ((v.layout.trans p).adjust _ _ _ _) v.layout.subset y

lemma pure (p : 0 < ε) (y : v.layout.paths.Z (S.sample C g ε) g.t S.m z b = 0) :
    let w := pathChange g.t S.m z
    Witness (S.tuned C g ε b w.re) (S.family C) (w.im*Complex.I) :=
  v.witness p (Complex.re_add_im _) y

lemma fixed (p : 0 < ε) (y : v.layout.paths.Z (S.sample C g ε) g.t S.m z b = 0) :
    Witness (S.tuned C g ε b 0) (S.family C) (pathChange g.t S.m z) :=
  v.witness p (by simp) y

include a
lemma outside (i : |b| ≤ ε) (j : ‖z‖ ≤ 5)
    (y : v.layout.paths.Z (S.sample C g ε) g.t S.m z b = 0) : 1 < |z.im| := by
  by_contra! u
  let W := transverse S.edges ε + constantZ (S.side S.edges) b
  have k : RangeOn S.sites W 0 := field_range.add field_range
  have q : Incident S.sites W (2*ε) := by
    rw [two_mul]
    exact (transverse_incident a.pos.le).add (costZ i)
  have h : HermitianOn S.sites W := (transverse_herm _ _).add (field_real _)
  apply v.strip a k q h j u
  rw [v.layout.physical] at y
  have l : S.potential (S.family C) g (z/S.m) 0 + W =
      S.potential (S.family C) g (z/S.m) b + transverse S.edges ε := by
    have l₀ : field (S.side S.edges) 2 (fun _ => 0) = 0 := by
      simp [field,Assembly.make,Assembly.single]
    dsimp only [W]
    rw [potential,potential,l₀,add_zero,constantZ,add_comm (transverse S.edges ε),← add_assoc]
  rwa [← total_add,l,total_add]

end Instance
end Slab
end Gibbs.Open3
