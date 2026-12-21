import ThermalSeparability.Strip.Recursion

/-!
# Conditional information along a strip

This proves the strip estimate for the original finite spin system.
A second form covers arbitrary ends contained beyond the outer cuts.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws Real Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

namespace Strip
variable {D d R l p : ℕ} {Λ : Box D d} {A C : Λ.Region} {b : ℝ} (P : Strip Λ A C l p)

def cost (D d R : ℕ) (M : ℝ) := (M*3^D + 2*penalty D d R)*(48*R)

theorem cost_pos {M : ℝ} (hM : 0 < M) (hR : 1 ≤ R) : 0 < cost D d R M := by
  have he : 0 ≤ penalty D d R := penalty_nonneg
  have hr : 0 < R := hR
  unfold cost;positivity

theorem bound {M : ℝ} (hM : 0 < M) (hR : 1 ≤ R) (hl : 1 ≤ l) (ha : A = P.front 0)
    (H : Λ.Local R b) (hb : 1 ≤ b)
    (mi : ∀ S : Λ.Region, Λ.mi H.σ S ≤ M*Λ.boundary S*√b) :
    P.decline H.σ l ≤ cost D d R M*b*p/(1+l) := by
  have h₀ : 0 ≤ b := by linarith
  have e : 0 ≤ penalty D d R := penalty_nonneg
  apply induction_bound (f:=P.decline H.σ) (M:=(M*3^D)*b*p) (E:=penalty D d R*b*p)
    hR (by positivity) (by positivity)
  · unfold cost
    linarith only [show 0 ≤ 2*penalty D d R*(48*R)*b*p by positivity]
  · unfold cost
    linarith only [show 0 ≤ M*3^D*(48*R)*b*p by positivity]
  · exact fun n _ => P.decline_start hM.le hl ha H hb mi n
  · intro n hn h hm ht
    exact (P.shorten hn).recurrence hm ht H h₀

theorem full_right (hc : C = univ.filter (fun x => l < P.level x)) : C = (P.front l)ᶜ := by
  ext x
  conv_lhs => rw [hc]
  simp [not_le]

end Strip

theorem strip_information : StripInformationLaw := by
  intro D d R hR
  obtain ⟨M,hM,mi⟩ := equilibrium_mi mutual_information D d R hR
  refine ⟨Strip.cost D d R M,Strip.cost_pos hM hR,?_⟩
  intro b hb Λ H A C l p P hl ha hc
  have h := P.bound hM hR hl (by rw [Strip.front];simpa using ha) H hb (mi b hb Λ H)
  have e := P.full_right hc
  unfold Strip.decline at h
  rw [←e] at h
  exact h

theorem strip_any (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region)
      (l p : ℕ) (_P : Strip Λ A C l p), 1 ≤ l →
      Λ.cmi H.σ A C ≤ K*b*p/(1+l) := by
  obtain ⟨K,hK,h⟩ := strip_information D d R hR
  refine ⟨K,hK,?_⟩
  intro b hb Λ H A C l p P hl
  let Q : Strip Λ (P.front 0) (P.front l)ᶜ l p :=
    ⟨P.level,P.lip,fun x hx => Nat.eq_zero_of_le_zero (P.mem_front.mp hx),
      fun x hx => lt_of_not_ge (fun he => mem_compl.mp hx (P.mem_front.mpr he)),P.width⟩
  have dis : Disjoint (P.front 0) (P.front l)ᶜ :=
    disjoint_left.mpr fun _ hx hy => mem_compl.mp hy (P.front_mono (Nat.zero_le _) hx)
  apply (cmi_mono H.σ dis (P.front_start 0) (P.end_outside le_rfl)).trans
  exact h _ hb _ H _ _ _ _ Q hl (by ext;simp [Q]) (by ext;simp [Q,not_le])

end ThermalSeparability
