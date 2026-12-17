import Magnets.AxisOrder.Hamiltonian
import Magnets.AxisOrder.Normalization

/-! # Applying the two-basis comparison to the actual finite-volume Hamiltonian -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

def coupling (d : ℕ) (r : Anisotropy) (K g : ℝ) : Coupling d :=
  match r with
  | .xxz => anisotropic K g
  | .ising => anisotropic K 0

def fieldValue (r : Anisotropy) (g : ℝ) := if r = .xxz then 0 else -g

def interaction (Λ : Region d) (E : Finset (Edge d)) (r : Anisotropy) (K g : ℝ) :=
  exchange E (coupling d r K g) + field Λ (fieldValue r g)

lemma easy_eq (c : IsCube Λ) (E : Finset (Edge d)) (r : Anisotropy) (K g : ℝ) :
    easyAxis c E r K g = magnet c E (coupling d r K g) (fieldValue r g) := by
  cases r <;> rfl

variable [Nonempty Λ] (W : Walsh Λ)

lemma shift_xxz (a : E ⊆ axial Λ) (K g : ℝ) :
    (xxz W a).all (K-g) g + total Λ (interaction Λ E .xxz K g) =
    (↑(K * E.card):ℂ) • (1 : Op (Bits Λ)) := by
  have l := fields Λ 0
  simp only [Complex.ofReal_zero,zero_smul,zero_add,neg_zero,zero_mul] at l
  rw [interaction,total_add,coupling,fieldValue,if_pos rfl,l,add_zero]
  exact edges (sub_internal a) K g

lemma shift_ising (a : E ⊆ axial Λ) (K g : ℝ) :
    (ising W (sub_internal a) (sub_short a)).all K g +
      total Λ (interaction Λ E .ising K g) =
    (↑(K * E.card + g * Λ.card):ℂ) • (1 : Op (Bits Λ)) := by
  have l := edges (sub_internal a) K 0
  simp only [sub_zero,Complex.ofReal_zero,zero_smul,add_zero] at l
  rw [interaction,total_add,coupling,fieldValue,if_neg (by decide)]
  change ((K:ℂ) • (∑ e ∈ E, pin Λ e) + (g:ℂ) • (∑ x ∈ Λ, reset (pt Λ x))) + _ = _
  rw [add_add_add_comm,l,fields,Complex.ofReal_add,add_smul]

variable {D : Energy (Bits Λ)} {r : Anisotropy}

theorem spin_walls (a : E ⊆ axial Λ) (w : I ⊆ E)
    (m : D.mat = total Λ (interaction Λ E r K g))
    (l : 0 < q) (b : q ≤ 1) (k : 4*log q⁻¹ ≤ K)
    (z : 0 ≤ g) (v : g ≤ K/2) (u : 16*g*budget d ≤ K*q^budget d) :
    (D.gibbs.mean (mask Λ I)).re ≤ (2*q)^I.card := by
  obtain ⟨W⟩ := walsh Λ
  have p : 4*g*budget d ≤ K/4 * q^budget d := by linarith
  have s := log_nonneg ((one_le_inv₀ l).mpr b)
  cases r with
  | xxz =>
    refine normalize (H:=(xxz W a).all (K-g) g) (a:=K*E.card) ?_
      ((xxz W a).suppression w l b (by linarith : log q⁻¹ ≤ K/4) (by linarith) z p)
    rw [m,shift_xxz]
  | ising =>
    let M := ising W (sub_internal a) (sub_short a)
    refine normalize (H:=M.all K g) (a:=K*E.card+g*Λ.card) ?_
      (M.suppression w l b (by linarith : log q⁻¹ ≤ K/4) (by linarith) z p)
    rw [m];exact shift_ising W a K g

end AxisOrder
end Magnets
