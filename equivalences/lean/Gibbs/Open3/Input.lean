import Gibbs.Open3.Steady
import Gibbs.Open3.Potential

/-! # Uniform complex backgrounds and the physical matrix sensors -/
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

lemma cube_sites (S : Slab d) : IsCube S.sites := ⟨S.y,S.w,rfl⟩

def density (c : Scales d) := marks c.δ d 2 (limitCost c)
lemma density_pos (c : Scales d) : 0 < density c := marks_pos c.pos _ _ _
lemma density_small (c : Scales d) : density c * 2 ≤ c.δ :=
  marks_small c.pos.le (limitCost_pos c).le

lemma allowed_zero (c : Scales d) : ‖(0:ℂ)‖ ≤ 3*c.e.K := by
  rw [norm_zero]
  linarith [c.e.Kpos]

lemma background_field (u : IsCube Λ) (h : ‖w‖ ≤ 1) (v : ‖β‖ ≤ 3*c.e.K) :
    Background Λ (S.potential P c w β) 2 (limitCost c) :=
  ⟨u,by decide,(limitCost_pos c).le,radius,incident h v,fun _ i _ j => form.commute i j⟩

lemma real_base (u : IsCube Λ) :
    Base Λ (S.potential P c 0 0) 2 (limitCost c) :=
  ⟨u,herm rfl,by decide,(limitCost_pos c).le,radius,incident (by simp) (allowed_zero c),
    fun _ i _ j => form.commute i j⟩

def device (S : Slab d) (P : Region d) (c : Scales d) (ε : ℝ)
    (box : Region d → Region d) (w β : ℂ) :=
  masker S.sites (S.potential P c w β) (transverse S.edges ε) box (density c)

def detector (S : Slab d) (P : Region d) (c : Scales d) (ε : ℝ)
    (box : Region d → Region d) (w β : ℂ) :=
  measured (density c) (S.device P c ε box w β)

lemma operate (a : Steady d (limitCost c) (density c) ε) (g : Cover S.sites 2 box)
    (h : ‖w‖ ≤ 1) (v : ‖β‖ ≤ 3*c.e.K) :
    Masked S.sites (S.potential P c w β) (transverse S.edges ε) 2 (density c)
      (S.device P c ε box w β) :=
  a.alone (background_field S.cube_sites h v) g

lemma tests (a : Steady d (limitCost c) (density c) ε) (g : Cover S.sites 2 box)
    (i : P ⊆ S.sites) :
    MatrixTests S c (S.detector P c ε box) := by
  constructor
  · intro z h b v
    have m := operate (P := P) a g h.le v
    refine ⟨sensor m,fun W j s => ?_⟩
    exact (measured_bound s (density_pos c).le (m.bound _ j)).trans
      (pow_le_pow_left₀ (mul_nonneg (density_pos c).le zero_le_two) (density_small c) _)
  · intro b v u W j s
    have m := operate (P := P) a g (by simp : ‖(0:ℂ)‖ ≤ 1) v
    exact measured_positive s (density_pos c).le
      (Matrix.nonneg_iff_posSemidef.mp (m.pos (herm u) (transverse_herm _ _) _ j))
  · intro z h W _ s
    exact measured_diff (Y' := fun w => S.device P c ε box w 0) _ s
      (masker_diff (fun w => S.potential P c w 0) (potential_diff i h.le) _ _ _ _)
  intro z h b v W _ j s
  have e := masker_local (background_field (S := S) (P := P) S.cube_sites h.le (allowed_zero c))
    (background_field (S := S) (P := P) S.cube_sites h.le v) g
    (transverse S.edges ε) (density c) (fun _ k => potential_off j k)
  rw [detector,detector,measured_eq,measured_eq,device,device,e]

end Slab
end Gibbs.Open3
