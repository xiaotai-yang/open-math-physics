import Magnets.Second.Boxes

/-! # Each device is charged only to the penalty in its own cell -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}

variable {loc : ι → Site d} {W₀ : ι → Op (Bits Λ)}

variable {G : Λ → Λ → Prop} {m δ : ℝ}

namespace Second

namespace Boxes
variable (p : Boxes c X Y S loc D₀ P A₀ B₀ r m)
include p

lemma supply (a : ℝ) : Supply c (Y \ X) (groupAt S loc (fun i => fine (P i) a)) :=
  p.penalties.supply (sq_nonneg a)

lemma below (a : ℝ) (i : ι) (j : i ∈ S) (t : loc i ∈ I) :
    (onsiteSum (groupAt S loc (fun k => fine (P k) a)) I - fine (P i) a).PosSemidef := by
  classical
  have r := assigned_mem.mpr ⟨j,t⟩
  rw [regroup,←sum_erase_eq_sub (f:=fun k => fine (P k) a) r]
  exact posSemidef_sum _ fun k h => (p.data _ (assigned_mem.mp (mem_of_mem_erase h)).1).gap.nn.smul
    (by exact_mod_cast sq_nonneg a)

lemma errors (g : Capacity S loc Q M) (k : 0 ≤ m) (t : Tuned M m b ε δ a) :
    ErrorTerms c (groupAt S loc (fun i => fine (P i) a))
      (groupAt S loc (fun i => error (P i) (A₀ i) (B₀ i) δ a))
      r (M*cost m δ a) := by
  have o := cost_nn k t.nn t.pos.le
  refine ⟨fun x _ => group_support (p.error_support δ a) x,fun x u => ?_⟩
  let H := onsiteSum (groupAt S loc (fun i => fine (P i) a)) (patch Q r x)
  have w (i) (j : i ∈ fiber S loc x) :
      Relative H (error (P i) (A₀ i) (B₀ i) δ a) (cost m δ a) := by
    obtain ⟨v,l⟩ := fiber_mem.mp j
    exact ((p.data _ v).estimate t.nn t.small t.pos t.exact_scale).up o
      (p.below _ _ v (by rw [l];exact center u))
  refine (Relative.sum _ (f:=fun _ => cost m δ a) w).mono
    (onsite_pos patch_sub (p.supply _).pos) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g x u)) o

lemma rotation (δ a : ℝ) :
    turn (p.layer δ).gate (∑ i ∈ S, physical (P i) (A₀ i) δ a) =
      onsiteSum (groupAt S loc (fun i => fine (P i) a)) Q + (∑ i ∈ S, B₀ i) +
      onsiteSum (groupAt S loc (fun i => error (P i) (A₀ i) (B₀ i) δ a)) Q := by
  rw [map_sum,regroup_all p.maps,regroup_all p.maps,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i t => ?_
  rw [(p.layer δ).single i t (p.energy_support _ t δ a),error]
  abel

end Boxes
end Second
end Chiral
end Magnets
