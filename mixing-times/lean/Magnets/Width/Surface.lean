import Magnets.Width.Grid

/-! # Surface-order bound with no connectivity or shape assumption -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

namespace Grid
variable {α β : Type} [DecidableEq α] {A : Finset α}

variable {n : ℕ}

lemma unique (p : 0 < n) {a b : ℤ} (h : a / (n:ℤ) = b / (n:ℤ))
    (e : rem p a = rem p b) : a = b := by
  have v : a % (n:ℤ) = b % (n:ℤ) := by rw [← rem_val p,← rem_val p,e]
  have w := Int.emod_add_mul_ediv a n
  rw [h,v,Int.emod_add_mul_ediv] at w
  exact w.symm

lemma layer_count (p : 0 < n) (r : Fin n) (Λ : Region (d+1)) (x : Site (d+1)) :
    (layer Λ (tag r) (Fin.last d) x).card ≤ n^d := by
  let f := fun (y : Site (d+1)) (i : Fin d) => rem p (y i.castSucc - r.val)
  have l : (layer Λ (tag r) (Fin.last d) x).card ≤ (univ : Finset (Fin d → Fin n)).card := by
    apply card_le_card_of_injOn f (fun y _ => mem_univ _)
    intro a j b k e
    obtain ⟨_,u,v⟩ := in_layer.mp j
    obtain ⟨_,u',v'⟩ := in_layer.mp k
    funext i
    induction i using Fin.lastCases with
    | last => exact v.trans v'.symm
    | cast i =>
      exact sub_left_inj.mp (unique p (congrFun (u.trans u'.symm) i.castSucc) (congrFun e i))
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin] using l

lemma grid_width (p : 0 < n) (Λ : Region (d+1)) :
    ∃ k : ℕ, k*n ≤ (d+1)*Λ.card ∧
      Width Λ (axial Λ) (((n^d+k)*degree (d+1):ℕ):ℝ) := by
  obtain ⟨r,q⟩ := exceptions p Λ
  exact ⟨_,q,sweeps (axial_short Λ) (axial_internal Λ) (tag r) (Fin.last d) _
    (n^d) (fun e m => label_change p r m) (fun x _ => layer_count p r Λ x)⟩

end Grid
end Magnets
