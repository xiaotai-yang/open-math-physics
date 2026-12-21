import ThermalSeparability.Powers.Tiling

/-!
A bounded-range term commutes through an initial list of weights and
its expectation is unchanged by a final list. At most one physical cut
is crossed. Linearity handles sums of such terms.
-/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : Op A}

variable {L J : List (Cut A)} {P : Cut A} {S T : Plan A} {t w K B : ℝ}

def Budget (L : List (Cut A)) (X : Op A) (K : ℝ) :=
  ∀ t w, 0 < w → ∀ S, Layout t w L S → Nested S → charge S t w X K

namespace Budget
theorem mono (h : Budget L X K) (k : K ≤ B) : Budget L X B :=
  fun _ _ hw _ hv hn => (h _ _ hw _ hv hn).mono k

theorem central (L : List (Cut A)) (c : ℂ) : Budget L (c • 1) 0 :=
  fun _ _ _ _ _ _ => charge.central _ _ _ c

theorem zero (L : List (Cut A)) : Budget L 0 0 := by
  simpa using central L 0

theorem scale (h : Budget L X K) (c : ℂ) : Budget L (c • X) (‖c‖*K) :=
  fun _ _ hw _ hv hn => (h _ _ hw _ hv hn).scale c

theorem neg (h : Budget L X K) : Budget L (-X) K := by simpa using h.scale (-1)

theorem sum {I : Type} {f : I → Op A} {c : I → ℝ} {s : Finset I}
    (h : ∀ i ∈ s, Budget L (f i) (c i)) : Budget L (∑ i ∈ s, f i) (∑ i ∈ s, c i) :=
  fun _ _ hw _ hv hn => charge.sum fun i hi => h i hi _ _ hw _ hv hn

theorem add (h : Budget L X K) (g : Budget L Y B) : Budget L (X+Y) (K+B) :=
  fun _ _ hw _ hv hn => (h _ _ hw _ hv hn).add (g _ _ hw _ hv hn)

end Budget

def Fits (D : Cut A) (X : Op A) :=
  ∃ M N : Op A, D.small.Contains M ∧ D.big.Outside N ∧ ‖M‖ ≤ 1 ∧ ‖N‖ ≤ 1 ∧ X = M*N

def Once (L : List (Cut A)) (X : Op A) :=
  L.Pairwise (fun D E => D.big.Outside X ∨ E.small.Contains X)

theorem budget_atom (hk : 0 ≤ K) (hx : ‖X‖ ≤ 1) (h : Once L X)
    (classify : ∀ D ∈ L, D.big.Outside X ∨ D.small.Contains X ∨ (2 ≤ K ∧ Fits D X)) :
    Budget L X K := by
  intro t w hw S hS hn ρ hp z hz hz'
  induction hS with
  | nil => simpa [gap,spin] using hk
  | @cons D L S T hD hL ih =>
    rw [Once,List.pairwise_cons] at h
    rw [Nested,List.pairwise_append] at hn
    rw [gap,spin_append]
    by_cases he : D.big.Outside X
    · rw [hD.outside hp he]
      exact ih h.2 (fun E k => classify E (List.mem_cons_of_mem _ k)) hn.2.1
    have all (s : Slot A) (hs : s ∈ T) : s.D.Contains X := by
      obtain ⟨E,hE,g,_⟩ := hL.locate hs
      exact ((h.1 E hE).resolve_left he).mono g
    have rest (s : Slot A) (hs : s ∈ T) : s.D.Contains (spin ρ t w z S X) :=
      spin_inside (fun r hr => hn.2.2 r hr s hs) (all s hs)
    rw [spin_drop hp hn.2.1 rest]
    rcases (classify D List.mem_cons_self).resolve_left he with hi|⟨hb,M,N,l,r,a,b,e⟩
    · rw [spin_drop hp hn.1 (fun _ hs => hD.inside hi hs),sub_self,norm_zero]
      exact hk
    have bound := hD.pair hp hw hz hz' l r a b
    rw [← e] at bound
    apply (norm_sub_le _ _).trans
    linarith only [hb,bound,(ρ.mean_bound X).trans hx]

end ThermalSeparability.Powers
