import Gibbs.Sweep.Centers

/-! # A retained interior with controlled loss around every removable site -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
structure Selected (ρ ν : State (Bits Λ)) (f : Site 2 → ℝ)
    (S W U : Region 2) (R r w : ℕ) (B θ η : ℝ) : Prop where
  inner : S ⊆ U
  outer : U ⊆ W
  size : ((W \ S).card:ℝ) ≤ 4*r*B
  error : ∑ x ∈ W \ S, f x ≤ 4*r*θ
  missing : cost 2 R η * (W \ U).card ≤ 4*r*θ
  localLoss : ∀ x ∈ U, Disjoint S (patch U R x) →
    Potential.loss ρ U R w x ≤ η ∧ Potential.loss ν U R w x ≤ η

lemma selection (f : Site 2 → ℝ) (u : ∀ x, 0 ≤ f x) (g : ρ.Faithful) (v : ν.Faithful)
    (z : 0 < r) (p : R ≤ w) (k : w ≤ r) (j : 0 < η) (b : 0 < B) (t : 0 < θ)
    (m : ((level Λ I R r r).card:ℝ) ≤ B*r^2)
    (c : combined ρ ν (centers I R r) w (level Λ I R r r) ≤ θ*r^2)
    (e : ∑ x ∈ level Λ I R r r, f x ≤ θ*r^2) :
    ∃ n < r, ∃ U, Selected ρ ν f (level Λ I R r n) (level Λ I R r (n+1)) U R r w B θ η := by
  have a (m n : ℕ) (h : m ≤ n) := level_mono Λ I R r h
  have l : ∀ i < r, combined ρ ν (centers I R r) w (level Λ I R r i) ≤
      combined ρ ν (centers I R r) w (level Λ I R r (i+1)) :=
    fun i _ => add_le_add (mono g (a _ _ i.le_succ) hood_sub _ _)
      (mono v (a _ _ i.le_succ) hood_sub _ _)
  obtain ⟨n,s,q,y,d⟩ := choose b t z (level Λ I R r) (level_mono _ _ _ _) u
    (add_nonneg (nonneg g hood_sub _ _) (nonneg v hood_sub _ _)) l m c e
  obtain ⟨U,i,w',h,j'⟩ := Potential.select g v p j (a n _ n.le_succ) hood_sub
    (Ω := centers I R r) (fun _ x => includes k (a (n+1) r s x))
  exact ⟨n,s,U,i,w',q,d,h.trans y,j'⟩

end Gibbs.Sweep
