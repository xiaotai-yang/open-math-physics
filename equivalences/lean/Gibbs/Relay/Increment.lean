import Gibbs.Relay.Source

/-! # The contribution of one source to a parity check -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Relay
local notation "𝔹" => ZMod 2
variable {g : Gate} {p q : Dir} {u v : Ports}
variable {a c : Assignment} {i j : Row} {s : Source} {t : Test}

def pulse (s : Source) (x : 𝔹) : Assignment := fun w => if w = s then x else 0
def increment (g : Gate) (t : Test) (s : Source) (x : 𝔹) :=
  check g (pulse s x) t

lemma increment_add (g : Gate) (t : Test) (s : Source) (x y : 𝔹) :
    increment g t s (x+y) = increment g t s x + increment g t s y := by
  have e : pulse s (x+y) = pulse s x + pulse s y := by
    funext w
    by_cases j : w = s <;> simp [pulse,j]
  exact (congrArg (fun a => check g a t) e).trans (check_add _ _ _ _)

@[simp] lemma increment_zero (g : Gate) (t : Test) (s : Source) :
    increment g t s 0 = 0 := by
  simpa using increment_add g t s 0 0

lemma increment_off (b : ¬used g s) (x : 𝔹) (t : Test) :
    increment g t s x = 0 := by
  rcases s with ⟨p,u⟩|z
  · change ¬g.live p at b
    have e (i : Row) : signal g (pulse (.inl (p,u)) x) i = 0 := by
      funext q
      by_cases h : g.live q
      · have k : q ≠ p := by rintro rfl;contradiction
        simp [signal,pulse,data,h,k]
      · simp [signal,h]
    have l : condition g (pulse (.inl (p,u)) x) t = 0 := by
      rcases t with ⟨_,_,_⟩|⟨_,_⟩ <;> simp only [condition,e,Pi.zero_apply,add_zero,Gate.read_zero]
    simp [increment,check,l,correction,pulse,guardPin]
  · exact (b trivial).elim

lemma split_sum {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → 𝔹) :
    ∑ s, (fun w => if w = s then a s else (0:𝔹)) = a := by
  funext w
  exact (map_sum (Pi.evalAddMonoidHom (fun _ : ι => 𝔹) w)
    (fun s w => if w = s then a s else 0) univ).trans (Fintype.sum_ite_eq w a)

lemma by_sources (g : Gate) (t : Test) (a : Assignment) :
    ∑ s, increment g t s (a s) = check g a t := by
  let f : Assignment →+ 𝔹 := ⟨⟨fun c => check g c t,check_zero g t⟩,
    fun v w => check_add _ v w t⟩
  have e : ∑ s, pulse s (a s) = a := split_sum a
  exact (map_sum f (fun s => pulse s (a s)) univ).symm.trans (congrArg f e)


end Gibbs.Relay
