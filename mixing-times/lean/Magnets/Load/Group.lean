import Magnets.Device.Reach

/-! # Assigning an arbitrary finite set of local terms to logical cells -/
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

def fiber (S : Finset ι) (loc : ι → Site d) (x : Site d) := S.filter fun i => loc i = x
def groupAt (S : Finset ι) (loc : ι → Site d) (F : ι → Op (Bits Λ)) (x : Site d) :=
  ∑ i ∈ fiber S loc x, F i
def assigned (S : Finset ι) (loc : ι → Site d) (I : Region d) := S.filter fun i => loc i ∈ I

lemma fiber_mem : i ∈ fiber S loc x ↔ i ∈ S ∧ loc i = x := mem_filter
lemma assigned_mem : i ∈ assigned S loc I ↔ i ∈ S ∧ loc i ∈ I := mem_filter

lemma regroup (S : Finset ι) (loc : ι → Site d) (F : ι → Op (Bits Λ)) (I : Region d) :
    onsiteSum (groupAt S loc F) I = ∑ i ∈ assigned S loc I, F i := by
  rw [←sum_fiberwise_of_maps_to (fun i k => (assigned_mem.mp k).2) F]
  refine sum_congr rfl fun x j => sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [fiber_mem,mem_filter,assigned]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ j⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

lemma regroup_all (p : ∀ i ∈ S, loc i ∈ Q) (F : ι → Op (Bits Λ)) :
    onsiteSum (groupAt S loc F) Q = ∑ i ∈ S, F i := sum_fiberwise_of_maps_to p F

def Capacity (S : Finset ι) (loc : ι → Site d) (Q : Region d) (M : ℕ) :=
  ∀ x ∈ Q, (fiber S loc x).card ≤ M

lemma capacity_of (g : ∀ x ∈ Q, (c.part x).card ≤ M)
    {point : ι → Site d} (v : ∀ i ∈ S, point i ∈ c.part (loc i))
    (u : Set.InjOn point S) : Capacity S loc Q M := by
  intro x h
  refine (card_le_card_of_injOn point ?_ (u.mono (filter_subset _ _))).trans (g x h)
  intro i t
  obtain ⟨m,rfl⟩ := fiber_mem.mp t
  exact v i m

lemma group_scale (S : Finset ι) (loc : ι → Site d) (F : ι → Op (Bits Λ)) (z : ℂ) :
    groupAt S loc (fun i => z • F i) = fun x => z • groupAt S loc F x := by
  funext x
  rw [groupAt,groupAt,Finset.smul_sum]

end Chiral
end Magnets
