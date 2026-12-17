import Magnets.Routes.Step

/-! # Simulating a graph by disjoint odd connected groups

The depth and exchange cost only depend on the maximum group size,
the bound on the cell size, the input exchange cost and the accuracy.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

variable {U₀ U₁ : Λ → Finset Λ} {L₁ H₁ P₁ : Λ → Op (Bits Λ)}
  {v₁ : Λ → Gate (Bits Λ)} {i₁ j₁ : Λ}

variable {R₀ Y₀ : Λ → Finset Λ}

def Route (d M n r : ℕ) (b ε w : ℝ) :=
  ∀ {Λ Q : Region d} {c : Cells Λ Q} {S : Finset Λ} {U : Λ → Finset Λ}
    {G₀ G : Λ → Λ → Prop} {A : Op (Bits Λ)},
    (∀ x ∈ Q, (c.part x).card ≤ M) →
    Bundles c S U → (∀ i ∈ S, Tract G i (U i) ∧ (U i).card ≤ n+1) →
    Respects S G₀ → Reaches U G₀ G → Stock c G₀ r b A →
    ∃ B, Step c (live c S) (live c (expand S U)) A B (n*r) ε ∧ Stock c G r w B

theorem route (d M n r : ℕ) (h : 0 ≤ b) (e : 0 < ε) :
    ∃ w : ℝ, 0 ≤ w ∧ Route d M n r b ε w := by
  induction n generalizing b ε with
  | zero =>
    refine ⟨b,h,?_⟩
    intro Λ Q c S U G₀ G A _ p l g t y
    obtain ⟨k,u⟩ := p.trivial (fun i j => (l i j).2) g t y
    rw [k,zero_mul]
    exact ⟨_,(Step.identity p.old.live _).loosen le_rfl e.le,u⟩
  | succ n ih =>
    have e' : 0 < ε/2 := by positivity
    obtain ⟨a,k,v⟩ := choose_amp b h e'
    obtain ⟨w,o,z⟩ := ih (b:=9*b + a^2*(M*2)) (by positivity) e'
    refine ⟨w,o,?_⟩
    intro Λ Q c S U G₀ G A b₀ p l g t y
    have f (i) (j : i ∈ S) := (l i j).1.split (n:=n) (l i j).2
    choose! V R hv using f
    have q : Refinement c S U G n V R := ⟨p,hv⟩
    obtain ⟨B,s,u⟩ := q.reduce b₀ g t k e'.le v y
    obtain ⟨F,j,m⟩ := z b₀ q.below (fun _ b => q.parts b) middle_edges middle_reaches u
    rw [q.union] at j
    exact ⟨F,(s.trans j).loosen (by rw [Nat.succ_mul,add_comm]) (by linarith),m⟩

lemma Bundles.bounded (p : Bundles c S U₀) (g : ∀ x ∈ Q, (c.part x).card ≤ M)
    (u : i ∈ S) : (U₀ i).card ≤ M+1 := by
  rw [←names_size]
  exact ((card_le_card (p.grouped u)).trans (g _ (p.maps _ u))).trans (Nat.le_succ _)

theorem Route.realize (q : Route d M M r b ε w) (h : ∀ x ∈ Q, (c.part x).card ≤ M)
    (p : Bundles c S U₀) (l : ∀ i ∈ S, Tract G i (U₀ i))
    (g : Respects S G₀) (t : Reaches U₀ G₀ G) (y : Stock c G₀ r b A)
    (s : expand S U₀ ⊆ T₀) (v : Placed c T₀) :
    ∃ B, Step c (live c S) (live c T₀) A B (M*r) ε ∧ Stock c G r w B := by
  obtain ⟨B,k,u⟩ := q h p (fun i j => ⟨l i j,p.bounded h j⟩) g t y
  exact ⟨B,k.more (live_mono _ s) v.live,u⟩

end Chiral
end Magnets
