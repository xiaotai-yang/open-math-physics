import Gibbs.Open3.Charges
import Gibbs.Open3.Fields

/-!
# One transverse strength for every perturbation range

The fixed term W and the external perturbation V each consume half of the
derivative budget. Positivity is required only when both the reference and
the total insertion are Hermitian. In this case the resulting object is a
Marked.Expansion and the existing quantum column estimates apply.
-/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Gibbs.Marked Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical
namespace Gibbs.Open3
variable {d r R k : ℕ} {Λ E : Region d} {D V W : Interaction d}
  {J q p : ℝ} {box : Region d → Region d} {Y : Region d → Op (Bits Λ)}

structure Masked (Λ : Region d) (D V : Interaction d) (k : ℕ) (p : ℝ)
    (Y : Region d → Op (Bits Λ)) : Prop where
  empty : Y ∅ = 1
  local_op : ∀ U ⊆ Λ, Supported U (Y U)
  factors : Factors (space d k) Λ Y
  bound : ∀ U ⊆ Λ, ‖Y U‖ ≤ 2^U.card
  pos : HermitianOn Λ D → HermitianOn Λ V → ∀ U ⊆ Λ, 0 ≤ Y U
  formula : Dilute.Z (pay p Y) Λ = ((1+p)^Λ.card) • relative (total Λ D) (total Λ V)

lemma Masked.real (m : Masked Λ D V k p Y) (h : HermitianOn Λ D) :
    Expansion Λ D V k p Y :=
  ⟨m.empty,m.local_op,m.factors,m.bound,m.pos h,m.formula⟩

def masker (Λ : Region d) (D V : Interaction d) (box : Region d → Region d) (p : ℝ) :=
  corrected p (function Λ D V box)

theorem weighted_expansion (a : Background Λ D k J) (g : Cover Λ k box)
    (n : 0 < p) (s : within d k p q) (u : RangeOn Λ W R) (v : RangeOn Λ V r)
    (h : Incident Λ W (allowance d k R J q)) (j : Incident Λ V (allowance d k r J q)) :
    Masked Λ D (W+V) k p (masker Λ D (W+V) box p) := by
  have z : path Λ D (W+V) box 0 = fun _ => 1 := funext fun _ => frame_zero _ _
  have e : path Λ D (W+V) box 1 = function Λ D (W+V) box := funext fun _ => frame_one _ _
  have b := g.boxes (W+V)
  have m := (combined_limit g a s.1 s.2.1 u v h j).major (dynamics Λ D (W+V) box)
    s.1 s.2.1 z (by rw [e];exact b.empty D)
  rw [e] at m
  obtain ⟨w,f,l,t⟩ := s.prepare n (sparse_id Λ) (a.factors b) (b.empty D) m
  refine ⟨w,fun _ _ => corrected_local (fun T _ => a.locality b T) p,f,l,?_,?_⟩
  · intro hD hV
    exact t (fun _ _ => rel_herm hD.total (batch_herm active_sub hV _ _))
  rw [masker,integrate n,b.full D]
  rfl

/-- The smallness parameter ε is fixed before the perturbation range r.
The reference D may include any bounded complex diagonal fields. -/
theorem fixed_first (d k R : ℕ) (J : ℝ) {p : ℝ} (n : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Λ : Region d} {D W V : Interaction d} {box : Region d → Region d},
      Background Λ D k J → Cover Λ k box →
      RangeOn Λ W R → Incident Λ W ε → RangeOn Λ V r → Incident Λ V δ →
      Masked Λ D (W+V) k p (masker Λ D (W+V) box p) := by
  obtain ⟨q,s⟩ := within_exists d k n
  refine ⟨_,allowance_pos d k R J s.1,fun r => ⟨_,allowance_pos d k r J s.1,?_⟩⟩
  exact fun a g u h v j => weighted_expansion a g n s u v h j

def transverse (E : Region d) (ε : ℝ) : Interaction d := field E 0 (fun _ => -(ε:ℂ))

lemma transverse_herm (E : Region d) (ε : ℝ) : HermitianOn Λ (transverse E ε) :=
  field_self (fun _ _ => by simp [IsSelfAdjoint])

lemma transverse_incident {ε : ℝ} (i : 0 ≤ ε) : Incident Λ (transverse E ε) ε :=
  field_incident i (fun _ _ => by rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg i])

theorem uniform_transverse (d k : ℕ) (J : ℝ) {p : ℝ} (n : 0 < p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {Λ E : Region d} {D V : Interaction d} {box : Region d → Region d},
      Base Λ D k J → Cover Λ k box → RangeOn Λ V r → Incident Λ V δ →
      Expansion Λ D (transverse E ε + V) k p
        (masker Λ D (transverse E ε + V) box p) := by
  obtain ⟨ε,h,f⟩ := fixed_first d k 0 J n
  refine ⟨ε,h,fun r => ?_⟩
  obtain ⟨δ,w,u⟩ := f r
  refine ⟨δ,w,?_⟩
  intro Λ E D V box a g v j
  exact (u (background a) g field_range (transverse_incident h.le) v j).real a.herm

end Gibbs.Open3
