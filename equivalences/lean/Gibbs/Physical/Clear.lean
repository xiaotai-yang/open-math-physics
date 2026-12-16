import Gibbs.Physical.Syndrome

/-! # Simultaneous repair of a local observation and local defects on all physical cuts -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}

variable {ξ : Site 2}

lemma remove {s : Bits (cube ξ i)} (h : isolated G X o s) (j : m ∈ X)
    (a : 0 < o) (y : Small X o) (v : Fixed G (crop ξ i) s m o u) :
    (code G _).read (write X s u) = (code G _).read s \ X := by
  ext p
  rw [mem_sdiff,fault,fault]
  constructor
  · rintro ⟨c,R,rfl,l,f⟩
    have t := (remove_one h j a y v l).mp f
    exact ⟨⟨c,R,rfl,l,t.1⟩,t.2⟩
  rintro ⟨⟨c,R,rfl,l,t⟩,b⟩
  exact ⟨c,R,rfl,l,(remove_one h j a y v l).mpr ⟨t,b⟩⟩

theorem clear (d : cube ξ i ⊆ padded k) (x : X ⊆ cube ξ i) (l : X.Nonempty)
    (a : 0 < o) (y : Small X o) {s : Bits (cube ξ i)}
    (h : isolated (board k w g) X o s) :
    ∃ v, (code (board k w g) _).read v = (code (board k w g) _).read s \ X ∧
      Match X v (zeros _) ∧ Match (cube ξ i \ hood (cube ξ i) X (budget*o)) v s := by
  obtain ⟨m,j⟩ := l
  by_cases r : i ≤ budget*o
  · have e (q : Site 2) (v : q ∈ cube ξ i) : q ∈ hood (cube ξ i) X (budget*o) :=
      mem_hood.mpr ⟨v,m,j,(cube_small _ _ _ (x j) _ v).mono r⟩
    refine ⟨zeros _,?_,fun _ _ => rfl,fun t u => ((mem_sdiff.mp u).2 (e _ t.property)).elim⟩
    rw [Code.zero]
    symm
    apply sdiff_eq_empty_iff_subset.mpr
    exact fun _ b => h (mem_inter.mpr ⟨b,e _ ((code _ _).sub s b)⟩)
  have b : scale*(radius o+4) < (i:ℤ) := lt_of_le_of_lt (covers a) (by omega)
  have j₀ : 20*(N*N*2*((o:ℤ)+2)) = radius o := by
    unfold radius Dilation.factor
    ring
  have j₁ : N*N*2*((o:ℤ)+2) < length k := by
    have := deep b d
    have := len_pos k
    omega
  have t : Wide (crop ξ i) (N*N*2*((o:ℤ)+2)) := fun z => j₀.symm ▸ wide_crop b z
  obtain ⟨u,v⟩ := Dilation.uniform (by omega) t j₁ le_rfl (annulus h j a y)
  exact ⟨_,remove h j a y v,erased v j y,outside v j a⟩

end Gibbs.Physical
