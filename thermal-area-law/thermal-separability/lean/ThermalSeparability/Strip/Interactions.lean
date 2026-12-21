import ThermalSeparability.Strip.Margins

/-! Spatial estimate uniform in the row spectator and in any other
independent copies. Use the matrix-unit expansion only on the bounded
support of one interaction. -/
noncomputable section
namespace ThermalSeparability.Strip
open Matrix Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {D d l p R : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

variable {V : Type} [Fintype V] [DecidableEq V]
  {j : Op Λ.Config →⋆ₐ[ℂ] Op V} {q : ℕ → Cut V} {I : List ℕ}

structure Along (j : Op Λ.Config →⋆ₐ[ℂ] Op V) (q : ℕ → Cut V) : Prop where
  inside : ∀ i X, Λ.Supported (P.front i) X → (q i).small.Contains (j X)
  outside : ∀ i X, Λ.Supported (P.front i)ᶜ X → (q i).big.Outside (j X)

variable {P}
def Spaced (R : ℕ) (I : List ℕ) := I.Pairwise fun i k => i+R ≤ k

theorem Along.once (h : P.Along j q) (hk : Spaced R I) (hz : Λ.InRange Z R)
    {X : Op Λ.Config} (hx : Λ.Supported Z X) : Once (I.map q) (j X) := by
  rw [Once,List.pairwise_map]
  apply List.Pairwise.imp _ hk
  intro i k e
  exact (P.range_split hz i).imp (fun v => h.outside _ _ (hx.mono v))
    (fun v => h.inside _ _ (hx.mono (v.trans (P.front_mono e))))

theorem Along.fits (h : P.Along j q) (i : ℕ) (a c : Λ.Basis Z) :
    Fits (q i) (j (Λ.lift Z (Matrix.single a c 1))) := by
  let L := Λ.alg (P.front i) (selector a c _)
  let T := Λ.alg (P.front i)ᶜ (selector a c _)
  refine ⟨j L,j T,h.inside i _ ⟨_,rfl⟩,h.outside i _ ⟨_,rfl⟩,
    (embed_norm _ _).trans ?_, (embed_norm _ _).trans ?_,?_⟩
  · unfold L; rw [alg_norm]; exact selector_norm _ _ _
  · unfold T; rw [alg_norm]; exact selector_norm _ _ _
  · rw [←map_mul,selector_product (P.front i)]; rfl

def crossing (P : Strip Λ A C l p) (R : ℕ) (I : List ℕ) (Z : Λ.Region) : ℝ :=
  if Disjoint Z (P.margins R I) then 0 else 2

theorem crossing_nonneg : 0 ≤ P.crossing R I Z := by unfold crossing;split <;> norm_num

theorem Along.atom (h : P.Along j q) (hk : Spaced R I) (hz : Λ.InRange Z R)
    (a c : Λ.Basis Z) :
    Budget (I.map q) (j (Λ.lift Z (Matrix.single a c 1))) (P.crossing R I Z) := by
  have hx : Λ.Supported Z (Λ.lift Z (Matrix.single a c 1)) := ⟨_,rfl⟩
  refine budget_atom crossing_nonneg ((embed_norm _ _).trans ?_) (h.once hk hz hx) ?_
  · change ‖Λ.alg Z _‖ ≤ 1
    rw [alg_norm]
    change opNorm _ ≤ 1
    rw [← sx_zero,sx_single _ le_rfl]
  intro W e
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
  unfold crossing
  split
  · rename_i e
    rcases P.range_inside hz hi e with m|m
    · exact Or.inl (h.outside _ _ (hx.mono m))
    · exact Or.inr (Or.inl (h.inside _ _ (hx.mono m)))
  exact Or.inr (Or.inr ⟨le_rfl,h.fits _ _ _⟩)

theorem Along.term (h : P.Along j q) (hk : Spaced R I) (H : Λ.Local R b) (Z : Λ.Region) :
    Budget (I.map q) (j (H.term Z)) (siteCost D d R * (‖H.term Z‖ * P.crossing R I Z)) := by
  by_cases he : H.term Z = 0
  · rw [he,map_zero,norm_zero,zero_mul,mul_zero]
    exact Budget.zero _
  obtain ⟨U,hU,g⟩ := supported_expansion (H.support Z)
  have hz := H.range Z he
  let F := fun x : Λ.Basis Z × Λ.Basis Z => U x.1 x.2 •
    j (Λ.lift Z (Matrix.single x.1 x.2 1))
  have hm (x : Λ.Basis Z × Λ.Basis Z) :
      Budget (I.map q) (F x) (‖H.term Z‖ * P.crossing R I Z) :=
    ((h.atom hk hz _ _).scale _).mono (mul_le_mul_of_nonneg_right (hU _ _) crossing_nonneg)
  have e : j (H.term Z) = ∑ x, F x := by rw [g,map_sum]; simp only [map_smul,F]
  rw [e]
  refine (Budget.sum (s:=univ) (fun x _ => hm x)).mono ?_
  have hd : 1 ≤ d := (Nat.succ_pos _).trans_le (Λ.bound (fun _ => 0))
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (basis_cost hd hz) (mul_nonneg (norm_nonneg _) crossing_nonneg)

def toll (D d R p n : ℕ) (b : ℝ) := 2*siteCost D d R*n*(R:ℝ)*p*b

theorem toll_nonneg {n : ℕ} (hb : 0 ≤ b) : 0 ≤ toll D d R p n b := by
  unfold toll siteCost; positivity

theorem Along.energy (h : P.Along j q) (hk : Spaced R I) (hl : ∀ i ∈ I, i+R ≤ l)
    (H : Λ.Local R b) (hb : 0 ≤ b) :
    Budget (I.map q) (j H.E.mat) (toll D d R p I.length b) := by
  rw [H.total,map_sum]
  refine (Budget.sum (s:=univ) (fun Z _ => h.term hk H Z)).mono ?_
  let E := univ.filter fun Z : Λ.Region => ¬ Disjoint Z (P.margins R I)
  have bound : ∑ Z ∈ E, ‖H.term Z‖ ≤ (P.margins R I).card * b := by
    apply sum_charge H
    intro Z hz _
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hz).2
    exact ⟨x,hy,hx⟩
  have eq : ∑ Z, ‖H.term Z‖ * P.crossing R I Z = (∑ Z ∈ E, ‖H.term Z‖) * 2 := by
    simp only [E,Finset.sum_mul,sum_filter,crossing,mul_ite,ite_mul,mul_zero,zero_mul,ite_not]
  rw [←Finset.mul_sum,eq]
  have hc : ((P.margins R I).card:ℝ) ≤ (I.length:ℝ)*((R:ℝ)*p) := by
    exact_mod_cast P.margins_card hl
  have he := bound.trans (mul_le_mul_of_nonneg_right hc hb)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ)≤2))
    (show 0 ≤ siteCost D d R by unfold siteCost; positivity)).trans_eq (by unfold toll;ring)

theorem Along.thermal (h : P.Along j q) (hk : Spaced R I) (hl : ∀ i ∈ I, i+R ≤ l)
    (H : Λ.Local R b) (hb : 0 ≤ b) :
    Budget (I.map q) (j (H.σ.eval log)) (toll D d R p I.length b) := by
  rw [Box.Local.σ,Energy.log_matrix,map_sub,map_neg,map_smul,map_one,sub_eq_add_neg]
  simpa only [add_zero] using (h.energy hk hl H hb).neg.add
    (Budget.central (I.map q) (log H.E.Z:ℂ)).neg

end ThermalSeparability.Strip
