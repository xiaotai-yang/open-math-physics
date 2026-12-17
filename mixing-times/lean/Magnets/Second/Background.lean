import Magnets.Second.Errors

/-! # The unchanged exchanges in the background -/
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

lemma background (g : 0 ≤ m) (t : Tuned M m b ε δ a)
    (y : Stock c G s b F) :
    ∃ R, ErrorTerms c (groupAt S loc (fun i => fine (P i) a))
      R (s+(r+r)) (12*(limit m * δ)*b) ∧
      turn (p.layer δ).gate F = F + onsiteSum R Q := by
  obtain ⟨f,rfl,h⟩ := y
  let R' := fun x => turn (p.layer δ).gate (f x) - f x
  have d : ∀ i ∈ S, ‖(rot (P i) (A₀ i) δ).val-1‖ ≤ limit m * δ :=
    fun _ i => ((p.data _ i).tangent t.nn t.small).near
  refine ⟨R',⟨?_,?_⟩,?_⟩
  · intro x u
    have e := (h _ u).support
    exact (((p.circuit δ).spread patch_sub e).weaken (c.mono (double_hood le_rfl))).sub
      (e.weaken (c.mono (hood_mono (Nat.le_add_right _ _))))
  · intro x u
    exact relative_norm (onsite_pos patch_sub (p.supply _).pos)
      ((p.layer δ).bonds_change d (mul_nonneg (limit_pos g).le t.nn) (h _ u))
  rw [onsite_turn]
  simp only [onsiteSum,R',sum_sub_distrib,Function.comp_apply]
  abel

lemma combined (g : Capacity S loc Q M) (k : 0 ≤ m) (t : Tuned M m b ε δ a)
    (y : Stock c G s b F) :
    ∃ R, ErrorTerms c (groupAt S loc (fun i => fine (P i) a)) R (s+(r+r)) ε ∧
      turn (p.layer δ).gate (F + ∑ i ∈ S, physical (P i) (A₀ i) δ a) =
        onsiteSum (groupAt S loc (fun i => fine (P i) a)) Q +
        (F + ∑ i ∈ S, B₀ i) + onsiteSum R Q := by
  obtain ⟨R,h,e⟩ := p.background k t y
  let Z := groupAt S loc (fun i => error (P i) (A₀ i) (B₀ i) δ a)
  have i := (p.errors g k t).weaken (mul_nonneg (by positivity) (cost_nn k t.nn t.pos.le))
    (p.supply _).pos (show r ≤ s+(r+r) by omega) le_rfl
  refine ⟨Z + R,⟨fun x v => (i.loc x v).add (h.loc x v),fun x v => ?_⟩,?_⟩
  · exact ((i.rel _ v).add (h.rel _ v)).mono (onsite_pos patch_sub (p.supply _).pos) t.total
  rw [map_add,e,p.rotation,onsite_add]
  unfold Z
  abel

theorem step (g : Capacity S loc Q M) (k : 0 ≤ m) (l : 0 ≤ ε) (t : Tuned M m b ε δ a)
    (y : Stock c G s b F) :
    Step c X Y (F + ∑ i ∈ S, B₀ i) (F + ∑ i ∈ S, physical (P i) (A₀ i) δ a)
      (s+(r+r)) ε := by
  obtain ⟨R,h,e⟩ := p.combined g k t y
  exact ⟨p.grow,l,(p.layer δ).gate,_,R,0,
    (p.circuit δ).up (Subset.refl _) p.inside (Nat.le_add_left _ _),
    p.supply a,h,by rw [zero_smul,zero_add,e]⟩

end Boxes
end Second
end Chiral
end Magnets
