import Gibbs.Contraction.Reduction

/-! # Applying the effect-conditioning theorem to shell measurements -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

lemma view_effect (m : ℕ) (t : T ⊆ Λ) {P : Op (Bits T)} (h : Effect P) :
    Effect (view m t P) :=
  ⟨Channel.embed_positive _ h.1, (embed_norm _ _).trans h.2⟩

lemma view_outside (t : T ⊆ Λ) (d : Disjoint T U) (P : Op (Bits T)) :
    Outside U (view m t P) := by
  intro u X
  exact (localOp_disjoint t u d P X).map (leftOp (Bits Λ) (Bath m))

variable {F : Family d}

theorem post (b : Bounds F R J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ H ∈ F, ∀ {I S T : Region d} {r : ℕ}, R ≤ r →
      ∀ (i : I ⊆ H.sites) (t : T ⊆ H.sites), I.Nonempty →
        hood H.sites I (3*r) ⊆ S → S ⊆ H.sites → Disjoint T (hood H.sites I (3*r)) →
        Post H i S (hood H.sites I r) t
          (C*((hood H.sites I (3*r)).card:ℝ)^3*exp (-c*r)) := by
  obtain ⟨C,c,p,q,k⟩ := b.conditioning
  refine ⟨C,c,p,q,?_⟩
  intro H h I S T r r' i t n v u d E P l
  have m := view_effect E.m t l
  obtain ⟨B,w⟩ := k H h (sub_hood (r := r) i) (hood_mono (by omega : r ≤ 3*r))
    hood_sub n (double_hood (by omega : r+(r+R) ≤ 3*r)) (hood_mono r') (E.shrink v u)
    (view E.m t P) m.1 m.2 (view_outside t d P)
  refine ⟨B,fun X => ?_⟩
  have e : E.value H.energy (localOp i X * localOp t P) =
      (E.energy H.energy).gibbs.mean (view E.m i X * view E.m t P) :=
    congrArg ((E.energy H.energy).gibbs.mean) (map_mul (leftOp H.Space (Bath E.m)) _ _)
  rw [e]
  exact w X

end Contraction
end Gibbs
