import JointAreaLaws.Distill.Fourier

/-! Destructive local tests of a single Bell bit. Communicating the
two measurement outcomes gives the syndrome at that coordinate. The
measured qubits are kept in place and will not be used for distillation. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace Screen
variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Nonempty O]

def measure (j : I) : Instrument (Str I) (Str I) B2 where
  op p := Instrument.linear (fun v x => if x j=p then v x else 0) (by
    intro v w c
    funext x
    by_cases h : x j=p <;> simp [h])
  total v := by
    change (∑ p,∑ x : Str I,‖if x j=p then v x else 0‖^2) = _
    rw [sum_comm];simp [apply_ite,mass]

def toggle (j : I) (e : Label I) : Label I := (e.1,e.2+delta j)

theorem toggle_bell (j : I) (e z : Label I) :
    bell (toggle j e) z = sign (z.1 j)*bell e z := by
  simp only [bell,toggle,chi_add,chi_flip (delta j),chi_delta]
  split <;> ring

theorem half_indicator (p a : B2) (v : ℂ) :
    (1/2:ℂ) * (v + sign p * (sign a * v)) = if a=p then v else 0 := by
  rcases binary p with h|h <;> rcases binary a with g|g <;> rw [h,g] <;> simp <;> ring

theorem collapse (j : I) (p q : B2) (e : Label I) :
    (measure j).both (measure j) (p,q) (bell e) = if p+q=e.1 j then
      (1/2:ℂ) • (bell e + sign p • bell (toggle j e)) else 0 := by
  funext z
  change (if z.2 j = q then if z.1 j=p then bell e z else 0 else 0) = _
  by_cases h : p+q=e.1 j
  · rw [if_pos h,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      toggle_bell,half_indicator]
    split
    · rfl
    rename_i hn
    split
    · rename_i hx
      symm
      refine if_neg ?_
      intro he
      have ht : z.1 j+z.2 j=e.1 j := congrFun he j
      rw [hx,← h] at ht
      exact hn (add_left_cancel ht)
    rfl
  rw [if_neg h,Pi.zero_apply]
  split
  · rename_i hy
    split
    · rename_i hx
      refine if_neg ?_
      intro he
      exact h (by rw [← hx,← hy];exact congrFun he j)
    rfl
  rfl

theorem test_bit (j : I) (g : B2 → Label I → Prop)
    (h : ∀ b,Corrects O (g b)) (hs : ∀ b e,g b e → g b (toggle j e)) :
    Corrects O (fun e => g (e.1 j) e) := by
  choose f hf hg using h
  refine ⟨_,LOCC.round (measure j) (measure j) (fun p => f (p.1+p.2)) (fun p => hf _),?_⟩
  intro e he
  refine sum_eq_zero ?_
  rintro ⟨p,q⟩ _
  rw [collapse]
  dsimp only
  split
  · rename_i hq
    rw [hq]
    apply (hf _).scaled
    rw [(hf _).erase _ _ _ (hg _ _ (hs _ _ he))]
    exact hg _ _ he
  exact (hf _).zero

def value (mode : Bool) (e : Label I) : Str I := if mode then e.2 else e.1

def perturb (mode : Bool) (j : I) (e : Label I) : Label I :=
  if mode then (e.1+delta j,e.2) else toggle j e

theorem test (mode : Bool) (j : I) (g : B2 → Label I → Prop)
    (h : ∀ b,Corrects O (g b)) (hs : ∀ b e,g b e → g b (perturb mode j e)) :
    Corrects O (fun e => g (value mode e j) e) := by
  cases mode
  · exact test_bit j g h hs
  have hh := test_bit j (fun b e => g b (e.2,e.1)) (fun b => (h b).flip)
    (fun b e he => hs b (e.2,e.1) he)
  exact hh.flip

end Screen
end JointAreaLaws.Distill
