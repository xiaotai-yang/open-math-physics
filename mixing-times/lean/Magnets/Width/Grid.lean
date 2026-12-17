import Magnets.Width.Layers

/-! # A shifted grid with few exceptional sites -/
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

def rem (p : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % (n:ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
    (Int.emod_lt_of_pos _ (by omega))⟩

lemma rem_val (p : 0 < n) (z : ℤ) : ((rem p z).val:ℤ) = z % (n:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

def exception (p : 0 < n) (Λ : Region d) (r : Fin n) :=
  univ.biUnion (fun i => Λ.filter fun x => rem p (x i) = r)

lemma average (p : 0 < n) (f : Fin n → ℕ) :
    ∃ r : Fin n, f r * n ≤ ∑ i, f i := by
  obtain ⟨r,_,m⟩ := exists_min_image univ f
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,p⟩,mem_univ _⟩)
  refine ⟨r,?_⟩
  have u : (∑ _ : Fin n, f r) ≤ ∑ i : Fin n, f i := sum_le_sum m
  rwa [sum_const,card_fin,smul_eq_mul,mul_comm] at u

lemma count_rem (p : 0 < n) (Λ : Region d) (i : Fin d) :
    ∑ r, (Λ.filter fun x => rem p (x i) = r).card = Λ.card := by
  let f := fun (x : Site d) => rem p (x i)
  have h : Set.MapsTo f (Λ : Set (Site d)) (↑(univ : Finset (Fin n)) : Set (Fin n)) :=
    fun _ _ => mem_univ _
  exact (card_eq_sum_card_fiberwise (s := Λ) (t := univ) (f:= f) h).symm

lemma count_one (p : 0 < n) (Λ : Region d) (r : Fin n) :
    (exception p Λ r).card ≤ ∑ i : Fin d, (Λ.filter fun x => rem p (x i) = r).card :=
  card_biUnion_le

lemma exceptions (p : 0 < n) (Λ : Region d) :
    ∃ r : Fin n, (exception p Λ r).card * n ≤ d * Λ.card := by
  obtain ⟨r,u⟩ := average p (fun r => (exception p Λ r).card)
  refine ⟨r,u.trans ((sum_le_sum fun r _ => count_one p Λ r).trans_eq ?_)⟩
  rw [sum_comm]
  simp only [count_rem,sum_const,card_fin,smul_eq_mul]

def tag (r : Fin n) (x : Site d) : Site d := fun i => (x i-r.val) / (n:ℤ)

lemma quotient (p : 0 < n) {r : Fin n} {z : ℤ} (b : rem p z ≠ r) :
    (z-1-r.val) / (n:ℤ) = (z-r.val) / (n:ℤ) := by
  have l : 0 < (n:ℤ) := by omega
  have a : (z - r.val) % (n:ℤ) ≠ 0 := by
    intro k
    have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr k
    rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ r.val) (by omega)] at e
    exact b (Fin.ext (by have := rem_val p z;omega))
  refine ((Int.ediv_emod_unique (r := (z-r.val) % (n:ℤ) - 1) l).mpr ⟨?_,?_,?_⟩).1
  · linarith only [Int.emod_add_mul_ediv (z-r.val) n]
  · have := Int.emod_nonneg (z-r.val) l.ne'
    omega
  · have := Int.emod_lt_of_pos (z-r.val) l
    omega

lemma label_change (p : 0 < n) (r : Fin n) (k : e ∈ axial Λ) :
    tag r e.1 = tag r e.2 ∨ e.1 ∈ exception p Λ r ∨ e.2 ∈ exception p Λ r := by
  obtain ⟨⟨_,b⟩,i,h⟩ := mem_axial.mp k
  by_cases a : rem p (e.2 i) = r
  · exact .inr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨b,a⟩⟩))
  left
  funext j
  by_cases u : i = j
  · subst j
    have l : e.1 i = e.2 i - 1 := by rw [h];simp [step]
    unfold tag
    rw [l,quotient p a]
  simp only [tag,h,step,if_neg u,add_zero]

end Grid
end Magnets
