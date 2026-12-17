import Magnets.Block.Slow
import Magnets.Filter.Barrier
import Magnets.AxisOrder.Area

/-! # From the local normal form to a surface-order lower bound on the time -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

open AxisOrder
variable [Nonempty Λ] {m : ℕ} {Δ : Interaction d}

open Contour Filter

/-- A certificate lies on a square of logical signs of width n. Only the
number of spins per cell and the support growth are capped by M. -/
def OrderedIsland (D : Energy (Bits Λ)) (n M : ℕ) : Prop :=
  ∃ (c : Cells Λ (cube (0:Site d) n)) (u : Gate (Bits Λ)),
    Expands u M ∧ Preserves u (c.blocks (cube 0 n)) ∧
    (∀ x ∈ cube (0:Site d) n, (c.part x).card ≤ M) ∧
    EvenLaw (frame u D).gibbs ∧
    centralMass (frame u D) c.pins ≤ exp (-(area d n)/8)

theorem of_normal {K ε : ℝ} {h R : Site d → Op (Bits Λ)} {c : Cells Λ (cube (0:Site d) n)}
    (d₂ : 2 ≤ d) (g : Expands u M) (l : Preserves u (c.blocks (cube 0 n)))
    (y : EvenLaw (frame u D).gibbs) (w : Normal (frame u D) c h R A K ε r M)
    (p : Normal.Accurate K ε M) (v : Normal.strength d ≤ K) :
    OrderedIsland D n M :=
  ⟨c,u,g,l,w.size,y,w.barrier d₂ y p v⟩

variable {F₀ : Family d}

theorem island_slow (d₂ : 2 ≤ d) (w : Bounds F₀ m J₀) (M : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ S ∈ F₀, ∀ [Nonempty S.sites], OrderedIsland S.energy n M →
      Lower S (exp (c*area d n)) := by
  obtain ⟨a,t,h,ht,y⟩ := slow w
  let c := 1/(8*a)
  have o : 0 < c := by unfold c; positivity
  refine ⟨c,o,?_⟩
  filter_upwards [cube_growth d₂ (half_pos o) (max t M) (4*(M*(2*m+1)^d))] with n l
  rintro S s ns ⟨b,u,g,r,z,e,v⟩
  let Q := cube (0:Site d) n
  have p : IsCube Q := ⟨0,n,rfl⟩
  have k : b.pins.Nonempty := by
    rw [←card_pos,b.count];exact card_pos.mpr p.nonempty
  have j : (M:ℝ) ≤ exp (c/2*area d n) := by
    linarith only [(max_le_iff.mp l.1).2,add_one_le_exp (c/2*area d n)]
  apply @y S s ns (b.blocks Q) b.pins (k.mono b.pins_sub) (b.inside (Subset.refl _))
    b.pins_sub u M r g (by rw [b.count,cube_card];exact l.2.1) e _ _ _ _
  · linarith only [ht,(max_le_iff.mp l.1).1]
  · apply (Nat.cast_le.mpr (b.size z (Subset.refl Q))).trans
    dsimp [Q]
    rw [cube_card]
    push_cast
    exact (mul_le_mul l.2.2 j (by positivity) (by positivity)).trans_eq
      (by rw [←exp_add];ring_nf)
  · exact v.trans_eq (by congr 1;unfold c;field_simp)

end Chiral
end Magnets
