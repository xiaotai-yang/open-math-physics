import Gibbs.Conditioning.Decay
import Gibbs.Tables.Spatial

/-!
# Measuring the exterior of an already perturbed system

Both Hamiltonians may include a bath and arbitrary exterior couplings.
The same new exterior is valid for the entire marginal.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker
namespace Gibbs

variable {d : ℕ} {S : Sample d} {I Z Q : Region d}
  {R s : ℕ} {J : ℝ} {F : Family d}

lemma Exterior.agrees (b : Exterior S.sites Q) (u : Q ⊆ S.sites) :
    Agrees u (total S.sites S.D) (leftOp S.Space (Bath b.m)) (b.energy S.energy).mat := by
  intro A
  rw [Exterior.energy_mat,S.energy_mat]
  change Commute (leftOp S.Space (Bath b.m) (total S.sites S.D) + b.V -
    leftOp S.Space (Bath b.m) (total S.sites S.D)) _
  rw [add_sub_cancel_left]
  exact b.off _ A

lemma Exterior.of_agrees {m : ℕ} {T : Energy (S.Space × Bath m)} (z : Z ⊆ S.sites)
    (t : Agrees z (total S.sites S.D) (leftOp S.Space (Bath m)) T.mat) :
    ∃ b : Exterior S.sites Z, ∀ A : Op S.Space,
      b.value S.energy A = T.gibbs.mean (leftOp S.Space (Bath m) A) := by
  let f := leftOp S.Space (Bath m)
  let b : Exterior S.sites Z :=
    ⟨m,T.mat - f (total S.sites S.D),T.hermitian.sub (embed_hermitian f S.herm.total), fun _ => t⟩
  have e : (b.energy S.energy).mat = T.mat := by
    rw [Exterior.energy_mat,S.energy_mat]
    change f (total S.sites S.D) + (T.mat - f (total S.sites S.D)) = T.mat
    abel
  exact ⟨b,fun A => T.mean_eq_of_mat_eq e _⟩

lemma double_hood {Λ : Region d} {a b c : ℕ} (h : a+b ≤ c) :
    hood Λ (hood Λ I a) b ⊆ hood Λ I c := by
  intro x hx
  obtain ⟨u,y,hy,k⟩ := mem_hood.mp hx
  obtain ⟨_,z,hz,l⟩ := mem_hood.mp hy
  exact mem_hood.mpr ⟨u,z,hz,(l.trans k).mono h⟩

abbrev ExternalOp {Λ X : Region d} (B : Exterior Λ X) := Op (Bits Λ × Bath B.m)

/-- The absolute, probability-weighted error holds even for rare outcomes. -/
theorem Bounds.conditioning (b : Bounds F R J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (S : Sample d), S ∈ F → ∀ {I Z Q : Region d} {s : ℕ},
      ∀ (i : I ⊆ Z) (z : Z ⊆ Q) (u : Q ⊆ S.sites), I.Nonempty →
      hood S.sites Z (s+R) ⊆ Q → hood S.sites I R ⊆ Z →
      ∀ (B : Exterior S.sites Q) (E : ExternalOp B), E.PosSemidef → ‖E‖ ≤ 1 →
      Outside Q E → ∃ B' : Exterior S.sites Z, ∀ A : Op (Bits I),
        let O := localOp (i.trans (z.trans u)) A
        let ρ := (B.energy S.energy).gibbs
        ‖ρ.mean (leftOp S.Space (Bath B.m) O * E) - ρ.mean E * B'.value S.energy O‖ ≤
          C * (Q.card:ℝ)^3 * exp (-c*s) * ‖A‖ := by
  obtain ⟨K,hK,k⟩ := conditioning_region d
  obtain ⟨C,c,hC,hc,l⟩ := buffer_decay d R b.nonneg hK.le
  refine ⟨C,c,hC,hc,?_⟩
  intro S hS I Z Q s i z u n p q B E he e o
  obtain ⟨T,t,m⟩ := k (D := B.energy S.energy) (E := E) b.nonneg S.herm (b.range S hS)
    (b.incident S hS) u (B.agrees u) (o u) he e p q n i z
  obtain ⟨B',r⟩ := Exterior.of_agrees (S := S) (T := T) (z.trans u) t
  have hn : (1 : ℝ) ≤ Q.card := by exact_mod_cast card_pos.mpr (n.mono (i.trans z))
  refine ⟨B', fun A => ?_⟩
  dsimp only
  rw [r]
  exact (m A).trans (mul_le_mul_of_nonneg_right (l _ _ hn (Nat.cast_nonneg _)) (norm_nonneg A))

end Gibbs
