import ThermalSeparability.Typical.Input

/-!
# An entropy inequality at finite replication number

There are two groups of cuts. Their total weights will be 1/2 and 1.
The same sum of local rank costs appears on both sides and cancels
before taking either limit.
-/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

variable [Nonempty A] [Nonempty B] {ρ : State (A × B)} {P : ℕ → Powers.Site B}
  {s : ℕ → ℝ} {w δ ε r x y K : ℝ} {m i : ℕ} {I J L : List ℕ}

theorem quiet_weaken {ρ : State C} (h : Quiet ρ x ε) (e : y ≤ x) :
    Quiet ρ y ε := fun E he b => h E he (b.trans (exp_le_exp.mpr e))

theorem read_list {ρ : State C} {p : ℕ → Powers.Site C}
    (h : ∀ i ∈ L, Quiet ((p i).red ρ) (m*(s i+x-2*δ)) ε) (hw : 0 < w) :
    Reading ρ ε (L.map fun i => fixed (p i) w)
      (spend L (price s m w δ) + (L.length*w)*(m*(x-3*δ)-1)) := by
  induction L with
  | nil => simpa [spend] using (Reading.nil (ρ:=ρ) (ε:=ε))
  | cons i L ih =>
    have e := Reading.cons (f:=fixed (p i) w) hw (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    unfold spend at e ⊢
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    convert e using 1
    simp only [fixed,price]; ring

theorem estimate (hr : ρ.Faithful)
    (hs : ∀ j ∈ I++J, 0 ≤ s j)
    (h0 : Profile (((P i).add A).red ρ) m r δ ε)
    (h1 : ∀ j ∈ i::(I++J), Profile ((P j).red (right ρ)) m (s j) δ ε)
    (hp : ∀ j ∈ I, Quiet (((rails A P j).small).red (output ρ)) (m*(s j+x-2*δ)) ε)
    (hg : ∀ j ∈ J, Quiet (((rails A P j).big).red (output ρ)) (m*(s j+y-2*δ)) ε)
    (hn : ordered P (i::(I++J)))
    (hw : 0 < w) (hb : w ≤ 1/2) (hw₁ : I.length*w = 1/2) (hw₂ : J.length*w = 1)
    (hδ : 0 ≤ δ) (he : 0 ≤ ε) (hε : (2+2*((I++J).length:ℝ))*ε ≤ 1/2)
    (hk : Budget ((I++J).map (rails A P)) (sndOp A (A × B) (ρ.eval log)) (m*K)) (hK : 0 ≤ K) :
    (m:ℝ)*(x/2+y - (r-s i)/2 - 8*K*w^2 - 6*δ) ≤ 2 + log 2 := by
  obtain ⟨W,hW,e,g⟩ := make_input h0 (h1 i List.mem_cons_self) hs
    (fun j hj => h1 j (List.mem_cons_of_mem _ hj)) hn hw (by linarith) hδ he
  have hI := read_list (p:=fun j => (rails A P j).small) hp hw
  have hJ := read_list (p:=fun j => (rails A P j).big) hg hw
  have hG : Growing (I.map (rails A P) ++ J.map (rails A P)) := by
    rw [← List.map_append,Growing,List.pairwise_map]
    rw [ordered,List.pairwise_cons] at hn
    exact hn.2.imp (fun h => Site.expand_grows h.add)
  have hY : ∀ D ∈ I.map (rails A P),
      entropyCondition (sndOp A (A × B) (ρ.eval log)) D := by
    intro D hD
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hD
    exact Site.entropy _ hr
  rw [List.map_append] at hk hW
  have hL := hI.append hJ
  have lc : moved w (I.map (rails A P)) = I.map (fun j => fixed (rails A P j).small w) := by rw [moved,List.map_map];rfl
  have rc : waiting w (J.map (rails A P)) = J.map (fun j => fixed (rails A P j).big w) := by rw [waiting,List.map_map];rfl
  rw [←lc,←rc] at hL
  have hQ := compare (P:=Site.allRight A (A × B)) (σ:=ρ) hr hG hY hk (by positivity) hw hb
    (by rwa [List.length_map]) (output_mat ρ).symm (by rw [fold_norm,root_hs]) hW e hL he
    (by rw [Site.allRight_inc,List.length_append,List.length_map,List.length_map]
        rw [List.length_append] at g hε
        linarith! only [g,hε])
  rw [hw₁,hw₂,spend,spend,spend,List.map_append,List.sum_append] at hQ
  have hδ' := mul_nonneg (Nat.cast_nonneg m) hδ
  linarith only [hQ,hδ']

end ThermalSeparability.Typical
