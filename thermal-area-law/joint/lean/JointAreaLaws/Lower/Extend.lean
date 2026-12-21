import JointAreaLaws.Lower.Rule
import JointAreaLaws.Lower.Code

/-! From a rule on the encoded subspace to a local physical term. -/
noncomputable section
namespace JointAreaLaws.Lower
open Equiv Matrix Gibbs Finset
open scoped Matrix.Norms.L2Operator Kronecker

namespace Rule
variable {D d : ℕ} {Λ : Box D d} {A : Λ.Region}

theorem diagonal_local (f : Λ.Basis A → ℂ) :
    Λ.Supported A (diagonal fun v => f ((Λ.split A).symm v).1) := by
  refine Box.supported_iff.mpr ⟨diagonal f,?_⟩
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : i = j <;> by_cases g : u = v <;>
    simp [Box.across,kroneckerMap_apply,h,g]

def extend (t : Rule (Λ.Basis A)) : Rule Λ.Config where
  jump v := Λ.split A (t.jump ((Λ.split A).symm v).1,((Λ.split A).symm v).2)
  sign v := t.sign ((Λ.split A).symm v).1
  amp v := t.amp ((Λ.split A).symm v).1
  invol := by intro v;simp [t.invol _]
  bounded _ := t.bounded _

theorem extend_support (t : Rule (Λ.Basis A)) : Λ.Supported A t.extend.term := by
  have h : Λ.Supported A t.extend.shift := by
    refine Box.supported_iff.mpr ⟨t.shift,?_⟩
    ext ⟨a,x⟩ ⟨b,y⟩
    by_cases h : x = y <;> simp [Box.across,shift_entry,extend,kroneckerMap_apply,h]
  have hs := diagonal_local (Λ := Λ) (A := A) fun i => phase (t.sign i)
  have ha := diagonal_local (Λ := Λ) (A := A) fun i => (t.amp i : ℂ)
  have hm : Λ.Supported A t.extend.matrix := ((Box.Supported.one A).sub (hs.mul h)).mul ha
  exact hm.star.mul hm

theorem implement {X : Type} (r : Rule X) (f : X → Λ.Config)
    (h : ∀ x x', Λ.Agree A (f x) (f x') → Λ.Agree A (f (r.jump x)) (f (r.jump x')) ∧
      r.sign x = r.sign x' ∧ r.amp x = r.amp x')
    (ho : ∀ x, Λ.Agree Aᶜ (f (r.jump x)) (f x)) :
    ∃ t : Rule Λ.Config, r.Maps t f ∧ Λ.Supported A t.term := by
  have hf : r.Factors (fun x => ((Λ.split A).symm (f x)).1) := by
    intro x y he
    obtain ⟨hg,hs,ha⟩ := h x y (Box.agree_iff.mpr he)
    exact ⟨Box.agree_iff.mp hg,hs,ha⟩
  obtain ⟨t,ht⟩ := r.factor hf
  refine ⟨t.extend,fun x => ⟨?_,(ht x).2⟩,extend_support t⟩
  apply (Λ.split A).symm.injective
  simp only [extend,symm_apply_apply]
  exact Prod.ext (ht x).1 (Box.agree_out.mp (ho x)).symm

end Rule

namespace Tape.Cmd
variable {m n : ℕ} [NeZero m]

theorem bound_scale (c : Clock m) (g : Cmd m) : |scale c g| ≤ 1 := by
  have hb : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have he : 1 ≤ Real.sqrt (2*m) := Real.one_le_sqrt.mpr (by linarith)
  cases g <;> simp only [scale,abs_one,le_refl]
  split
  · rw [abs_inv,abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ he
  simp

def rule (e : Fin n) (g : Cmd m) : Rule (Good m n) where
  jump := next e g
  sign p := twist (p.1.val e) g
  amp p := scale (p.1.val e) g
  invol := next_twice e g
  bounded _ := bound_scale _ _

theorem implement (e : Fin n) (g : Cmd m) :
    ∃ t : Rule (chain m n).Config, (rule e g).Maps t (code m n) ∧
      (chain m n).Supported (window (center e g)) t.term := by
  apply Rule.implement
  · intro p q h
    have hv : sees (logical p).2 (logical q).2 e g.whereAt := sameSees h
    obtain ⟨h₁,h₂,_⟩ := hv.local_obs g
    exact ⟨sameOutput (g := g) (e := e) (logical_legal p) (logical_legal q) h,h₂,h₁⟩
  · exact fun p => outsideOutput e g (logical_legal p)

def device (e : Fin n) (g : Cmd m) := (implement e g).choose

theorem device_maps (e : Fin n) (g : Cmd m) :
    (rule e g).Maps (device e g) (code m n) := (implement e g).choose_spec.1

theorem device_local (e : Fin n) (g : Cmd m) :
    (chain m n).Supported (window (center e g)) (device e g).term :=
  (implement e g).choose_spec.2

end Tape.Cmd
end JointAreaLaws.Lower
