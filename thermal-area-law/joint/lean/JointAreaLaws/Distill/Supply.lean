import JointAreaLaws.Distill.Reserve

/-! Transport a distillation certificate under changes of local
computational basis and independent parallel copies. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs
variable {A B U V I X L : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
  [Fintype I] [DecidableEq I] [Fintype X] [Fintype L] [DecidableEq L]

variable {P Q : Type} [Fintype P] [Fintype Q]

inductive Supply {A B : Type} [Fintype A] [Fintype B] : Op (A × B) → ℝ → Prop
  | mk {U V I X : Type} [Fintype U] [Fintype V] [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype X] (M : Mix A B X) (D : Decoder A B U V I) {r : ℝ}
      (hk : 100000000000 ≤ Fintype.card I)
      (h : (Fintype.card I:ℝ)*(6/25) < D.mean M)
      (hr : r ≤ (Fintype.card I:ℝ)/512 * log 2) : Supply M.mat r

variable {ρ : Op (A × B)} {r : ℝ}
theorem Supply.achieves (h : Supply ρ r) : Achieves ρ r := by
  cases h with
  | @mk U V I X _ _ _ _ _ _ M D _ hk hm hr =>
    have hh : (0:ℝ) ≤ Fintype.card I := by positivity
    exact (D.rate M (by linarith)).weaken (hr.trans
      (mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by norm_num))))

theorem Supply.product (h : Supply ρ r) (L : Type) [Fintype L] [DecidableEq L] [Nonempty L] :
    Supply (tensor L ρ) (Fintype.card L * r) := by
  cases h with
  | mk M D hk hm hr =>
    rw [← copies_mat]
    refine .mk _ (D.parallel L) ?_ ?_ ?_
    · rw [Fintype.card_prod];exact hk.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    · rw [Decoder.mean_parallel,Fintype.card_prod,Nat.cast_mul,mul_assoc]
      exact mul_lt_mul_of_pos_left hm (by positivity)
    rw [Fintype.card_prod,Nat.cast_mul,mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)

def Mix.transport (M : Mix A B X) (f : P ≃ A) (g : Q ≃ B) : Mix P Q X where
  p := M.p
  pos := M.pos
  total := M.total
  ket x z := M.ket x (f z.1,g z.2)
  norm x := ((f.prodCongr g).sum_comp (fun z => ‖M.ket x z‖^2)).trans (M.norm x)

def Decoder.transport (D : Decoder A B U V I) (f : P ≃ A) (g : Q ≃ B) : Decoder P Q U V I :=
  ⟨f.toEmbedding.trans D.fst,g.toEmbedding.trans D.snd,D.keep⟩

omit [Fintype A] [Fintype B] [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
  [Fintype I] [DecidableEq I] in
theorem Decoder.transport_branch (D : Decoder A B U V I) (f : P ≃ A) (g : Q ≃ B)
    (v : Vec A B) (t : U × V) :
    branch (D.transport f g).fst (D.transport f g).snd (fun z => v (f z.1,g z.2)) t =
      branch D.fst D.snd v t := by
  funext z
  by_cases hh : (t,z) ∈ Set.range D.record
  · obtain ⟨⟨a,b⟩,he⟩ := hh
    obtain ⟨p,rfl⟩ := f.surjective a
    obtain ⟨q,rfl⟩ := g.surjective b
    unfold branch;rw [← he]
    exact (plant_in (D.transport f g).record _ (p,q)).trans (plant_in D.record _ (f p,g q)).symm
  have ho : (t,z) ∉ Set.range (D.transport f g).record :=
    fun ⟨x,hx⟩ => hh ⟨(f x.1,g x.2),hx⟩
  exact (plant_out _ _ _ ho).trans (plant_out _ _ _ hh).symm

theorem Supply.transport (h : Supply ρ r) (f : P ≃ A) (g : Q ≃ B) :
    Supply (ρ.submatrix (f.prodCongr g) (f.prodCongr g)) r := by
  cases h with
  | mk M D hk hm hr =>
    refine Supply.mk (M.transport f g) (D.transport f g) hk ?_ hr
    rw [Decoder.mean_eq] at hm ⊢
    have he (x) : (D.transport f g).gain ((M.transport f g).ket x) = D.gain (M.ket x) := by
      unfold Decoder.gain
      change (∑ u,∑ e,prob (branch (D.transport f g).fst (D.transport f g).snd
        (fun z => M.ket x (f z.1,g z.2)) u) e * yieldScore (D.keep u) e) = _
      simp only [Decoder.transport_branch]
    simp only [he]
    exact hm

end JointAreaLaws.Distill
