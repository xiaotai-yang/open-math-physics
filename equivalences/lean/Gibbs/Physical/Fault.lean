import Gibbs.Physical.Spins

/-! # Each binary equation has its own physical defect location -/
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

def check (G : Pt → Gate) (s : Bits Λ) (c : Pt) (R : Rule) : 𝔹 :=
  (G c).read (ports (field s) c) R

def occurs (G : Pt → Gate) (s : Bits Λ) (m : Site 2) :=
  ∃ c R, socket c R = m ∧ foot c ⊆ Λ ∧ check G s c R ≠ 0

lemma occur_at : occurs G s (socket c R) ↔ foot c ⊆ Λ ∧ check G s c R ≠ 0 := by
  constructor
  · rintro ⟨d,S,h,v,b⟩
    obtain ⟨rfl,rfl⟩ := socket_inj h
    exact ⟨v,b⟩
  exact fun h => ⟨c,R,rfl,h⟩

lemma check_add (G : Pt → Gate) (s v : Bits Λ) (c : Pt) (R : Rule) :
    check G (s ⊻ v) c R = check G s c R + check G v c R := by
  simp only [check,port_add,Gate.read_add]

lemma xor {x y : 𝔹} : x+y ≠ 0 ↔ (x ≠ 0 ∧ ¬ y ≠ 0) ∨ (y ≠ 0 ∧ ¬ x ≠ 0) := by
  decide +revert

def code (G : Pt → Gate) (Λ : Region 2) : Code Λ where
  cells := Λ
  inside := Subset.refl _
  read s := Λ.filter (occurs G s)
  sub _ := filter_subset _ _
  plus s v := by
    ext x
    by_cases h : ∃ c R, socket c R = x
    · obtain ⟨c,R,rfl⟩ := h
      simp only [mem_filter,occur_at,check_add,xor,mem_symmDiff]
      tauto
    have k (u : Bits Λ) : ¬occurs G u x := by
      rintro ⟨c,R,i,_⟩;exact h ⟨c,R,i⟩
    simp [mem_symmDiff,k]

lemma fault : m ∈ (code G Λ).read s ↔ occurs G s m :=
  mem_filter.trans (and_iff_right_of_imp (by
    rintro ⟨c,R,rfl,h,_⟩;exact h (socket_mem _ _)))

lemma fault_at : socket c R ∈ (code G Λ).read s ↔ foot c ⊆ Λ ∧ check G s c R ≠ 0 :=
  fault.trans occur_at

lemma passes : Dilation.Passes G (field s) c ↔ ∀ R, check G s c R = 0 :=
  Gate.ok_iff

end Gibbs.Physical
