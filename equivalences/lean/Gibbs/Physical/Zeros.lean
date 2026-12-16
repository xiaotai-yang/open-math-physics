import Gibbs.Physical.Energy

/-! # A uniform complex neighborhood for every open cut of the array -/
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
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {K : ℝ} {S : Sample 2}

def Cold (K : ℝ) :=
  0 ≤ K ∧ Real.exp (-K)*2 ≤ Merge.activity 2 budget (budget+1)

def sample (k : ℕ) (w : Style) (g : Gate) (K : ℝ) : Sample 2 :=
  ⟨square k,⟨_,_,rfl⟩,table k (board k w g) K,hermitian⟩
def family (w : Style) (g : Gate) (K : ℝ) : Family 2 := Set.range fun k => sample k w g K

def collection (K : ℝ) : Family 2 :=
  {S | ∃ k w g, S.sites ⊆ padded k ∧ S.D = table k (board k w g) K}

theorem regular (h : 0 ≤ K) (w : Style) (g : Gate) : Regular (family w g K) := by
  refine ⟨stride,limit K,mul_nonneg (Nat.cast_nonneg _) h,?_,?_⟩
  · rintro _ ⟨_,rfl⟩;exact finite_range
  · rintro _ ⟨_,rfl⟩;exact norm_limit h

lemma included (w : Style) (g : Gate) (K : ℝ) :
    localize (family w g K) ⊆ collection K := by
  rintro T ⟨_,⟨k,rfl⟩,h,e⟩
  exact ⟨k,w,g,h.trans (inner _),e⟩

theorem nonvanishing (h : Cold K) : ZeroFree (collection K) := by
  refine Merge.uniform (J := limit K) (Real.exp_pos _) budget_large le_rfl h.2 ?_
  rintro S ⟨k,w,g,i,l⟩
  rw [l]
  exact ⟨base S.cube h.1,_,priced i,clearing S.cube i⟩

theorem all_open (h : Cold K) (w : Style) (g : Gate) :
    ZeroFree (localize (family w g K)) := (nonvanishing h).weaken (included _ _ _)

end Gibbs.Physical
