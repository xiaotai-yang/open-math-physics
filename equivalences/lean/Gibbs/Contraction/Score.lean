import Gibbs.Contraction.Reverse

/-! # The difference on the interior is estimated by two effects on the shell -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d}

def Difference (H : Sample d) (B C : Exterior H.sites S) (Y : Op H.Space) :=
  (B.value H.energy Y - C.value H.energy Y)/2

def prediction (H : Sample d) (B C : Exterior H.sites S)
    (t : T ⊆ H.sites) (δ : ℝ) :=
  ∃ (E : Exterior H.sites S) (P N L : Op (Bits T)),
    Effect P ∧ Effect N ∧ L.IsHermitian ∧ ‖L‖ ≤ 1 ∧
    E.value H.energy (localOp t P) = E.value H.energy (localOp t N) ∧
    E.value H.energy (localOp t P) + E.value H.energy (localOp t N) =
      Difference H B C (localOp t L) ∧
    ∀ {A : Region d} (u : A ⊆ H.sites), A ⊆ S → Disjoint A T →
      ∀ X : Op (Bits A), X.IsHermitian → ‖X‖ ≤ 1 →
        ‖Difference H B C (localOp u X) -
          E.value H.energy (localOp u X * localOp t (P - N))‖ ≤ δ

theorem predict (b : Bounds F R J) (w : H ∈ F) (a : S ⊆ H.sites)
    (h : (H.sites \ S).Nonempty) (i : H.sites \ S ⊆ Q) (q : Q ⊆ H.sites)
    (k : hood H.sites (H.sites \ S) r ⊆ Q) (B C : Exterior H.sites S) :
    prediction H B C ((sdiff_subset : Q \ (H.sites \ S) ⊆ Q).trans q)
      (4 * Real.sqrt (recoveryError d R J (cutMass H.sites S H.D) r)) := by
  let T := Q \ (H.sites \ S)
  have t : T ⊆ H.sites := sdiff_subset.trans q
  obtain ⟨E,V,z,n,o,l⟩ := Flag.fair a B C
  obtain ⟨P,p⟩ := recover_in b w a h i q k E
  let ρ := (E.energy H.energy).gibbs
  let Z := (1 : Op H.Space) ⊗ₖ V
  have v := marker_kept i q V
  obtain ⟨G,g,m,d,y⟩ :=
    (keep_layer i q).estimator P p (E.energy H.energy).faithful z n v
  obtain ⟨D,N,L,u₁,u₂,u₃,u₄,x,u₅,u₆⟩ := d.effects g m o
  have e (X : Op H.Space) : ρ.mean (Z * leftOp H.Space (Bath E.m) X) =
      Difference H B C X := l X
  refine ⟨E,D,N,L,u₁,u₂,u₃,u₄,u₅,u₆.trans (e _),?_⟩
  intro A u a' b' X x' p'
  have k' : Disjoint A (H.sites \ S) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (a' h₁)
  have r' : ∀ Y : Op (Bits T), Commute (view E.m u X) (view E.m t Y) :=
    fun Y => (localOp_disjoint u t b' X Y).map (leftOp H.Space (Bath E.m))
  have h' := y.interior z g v (interior_remote u i q k' X)
    (embed_hermitian (view E.m u) x') ((embed_norm _ X).trans p') r'
  rw [← e]
  change ‖ρ.mean (Z * leftOp H.Space (Bath E.m) (localOp u X)) -
    ρ.mean (leftOp H.Space (Bath E.m) (localOp u X * localOp t (D-N)))‖ ≤ _
  rw [map_mul,← x]
  exact h'

end Contraction
end Gibbs
