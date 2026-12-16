import Gibbs.Shell.Geometry

/-! # The exact regional energy is the sum of its singleton energies -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shell
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}
  {D₀ : Layout d} {U V X : Op (D₀.V Λ)} {i : I ⊆ Λ} {j : W ⊆ Λ}
  {G : Energy (Bits Λ)} {F : Family d} {Z : Sample d} {ε : ℝ}
open Front
open scoped Classical

lemma singleton (G : Energy (Bits Λ)) (x : Λ) :
    Parent.region G {x.val} = Parent.termAt G x := by
  rw [Parent.region,sum_eq_single x,if_pos (mem_singleton_self _)]
  · intro y _ p
    exact if_neg (fun k => p (Subtype.ext (mem_singleton.mp k)))
  simp

lemma region (G : Energy (Bits Λ)) (l : S ⊆ Λ) :
    Parent.region G S = ∑ x ∈ S, Parent.region G {x} := by
  have e : Λ.filter (fun x => x ∈ S) = S := by
    ext x
    exact mem_filter.trans ⟨And.right,fun k => ⟨l k,k⟩⟩
  conv_rhs => rw [←e,sum_filter,←sum_coe_sort]
  rw [Parent.region]
  exact sum_congr rfl fun x _ => by rw [singleton]

lemma singleApprox (b : Parent.Localized Z {x} D a) :
    Approximable (Layout.data d) x (Parent.region Z.energy {x}) D a := by
  simp only [Parent.Localized,card_singleton,Nat.cast_one,one_mul] at b
  exact ⟨(Parent.region_psd _ _).isHermitian,b⟩

lemma parent_series (l : 0 < D) (v : 0 < a) (h : ∀ I, Parent.Localized Z I D a) :
    ∃ N Y, Expansion (Layout.data d) (Λ := Z.sites)
      (fun x => Parent.region Z.energy {x}) Y (factor D a) (a/5) N :=
  expansion l v (fun _ _ => singleApprox (h _))

end Gibbs.Shell
