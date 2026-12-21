import JointAreaLaws.LocalTerms

/-!
Decompose the energy by support. The two exterior terms are arbitrary
Hermitian matrices. All remaining terms are paid for by a set of sites
that meets their supports.
-/
noncomputable section
namespace JointAreaLaws.Box
open Matrix Gibbs CkgGap Finset
open scoped Kronecker Matrix.Norms.L2Operator

variable {D d k R : ℕ} {Λ : Box D d} {b : ℝ}

theorem supported_energy (H : Λ.Local R b) (A : Λ.Region) (s : Finset Λ.Region)
    (hs : ∀ Z ∈ s, Z ⊆ A) :
    ∃ E : Energy (Λ.Basis A), (∑ Z ∈ s, H.term Z) = Λ.lift A E.mat := by
  classical
  let V := ∑ Z ∈ s,H.term Z
  let v : Λ.Basis Aᶜ := fun _ => 0
  let f := fun a => Λ.split A (a,v)
  let B := V.submatrix f f
  have hv : V.IsHermitian := by
    unfold V IsHermitian
    rw [conjTranspose_sum]
    exact sum_congr rfl fun Z _ => (H.hermitian Z).eq
  have he : B.IsHermitian := hv.submatrix f
  refine ⟨Energy.ofHermitian B he,?_⟩
  rw [Energy.ofHermitian_mat]
  ext x y
  obtain ⟨⟨a,r⟩,rfl⟩ := (Λ.split A).surjective x
  obtain ⟨⟨c,t⟩,rfl⟩ := (Λ.split A).surjective y
  simp only [lift,submatrix_apply,Equiv.symm_apply_apply,kroneckerMap_apply,B,V,f,
    Matrix.sum_apply,Finset.sum_mul]
  refine sum_congr rfl fun Z hz => ?_
  obtain ⟨L,hL⟩ := Λ.across_left (H.support Z) (hs Z hz)
  change Λ.across A (H.term Z) (a,r) (c,t) =
    Λ.across A (H.term Z) (a,v) (c,v) * (1 : Op (Λ.Basis Aᶜ)) r t
  simp [hL,kroneckerMap_apply]

namespace Zones
variable (P : Λ.Zones k)

theorem pack_lift_L (X : Op (Λ.Basis P.L)) :
    (Λ.lift P.L X).submatrix P.pack P.pack =
    matKron (matKron X (1 : Op (Λ.Basis P.R))) (1 : Op (Layer P.slabs)) := by
  ext a d
  have he : (∀ i, i ∉ P.L → P.pack a i = P.pack d i) ↔
      a.1.2 = d.1.2 ∧ a.2 = d.2 := by
    rw [P.forall_zone (fun i x y => i ∉ P.L → x = y)]
    have hr (i : ↥P.R) : i.val ∉ P.L := by
      have := P.mem.mp i.property
      rw [L,mem]; omega
    have hm (r : Fin k) (i : ↥(P.M r)) : i.val ∉ P.L := by
      have := P.mem.mp i.property
      rw [L,mem]; omega
    constructor
    · rintro ⟨_,h,g⟩
      exact ⟨funext fun i => h i (hr i),funext fun r => funext fun i => g r i (hm r i)⟩
    · rintro ⟨h,g⟩
      exact ⟨fun i hi => (hi i.property).elim, fun i _ => congrFun h i,
        fun r i _ => congrFun (congrFun g r) i⟩
  have hl (u : P.Grid) : ((Λ.split P.L).symm (P.pack u)).1 = u.1.1 :=
    funext (P.pack_L u)
  simp only [submatrix_apply,lift_apply,hl,he,matKron,Matrix.one_apply,ite_and,mul_ite,
    mul_one,mul_zero]
  split_ifs <;> rfl

theorem pack_lift_R (X : Op (Λ.Basis P.R)) :
    (Λ.lift P.R X).submatrix P.pack P.pack =
    matKron (matKron (1 : Op (Λ.Basis P.L)) X) (1 : Op (Layer P.slabs)) := by
  ext a d
  have he : (∀ i, i ∉ P.R → P.pack a i = P.pack d i) ↔
      a.1.1 = d.1.1 ∧ a.2 = d.2 := by
    rw [P.forall_zone (fun i x y => i ∉ P.R → x = y)]
    have hl (i : ↥P.L) : i.val ∉ P.R := by
      have := P.mem.mp i.property
      rw [R,mem]; omega
    have hm (r : Fin k) (i : ↥(P.M r)) : i.val ∉ P.R := by
      have := P.mem.mp i.property
      rw [R,mem]; omega
    constructor
    · rintro ⟨h,_,g⟩
      exact ⟨funext fun i => h i (hl i),funext fun r => funext fun i => g r i (hm r i)⟩
    · rintro ⟨h,g⟩
      exact ⟨fun i _ => congrFun h i,fun i hi => (hi i.property).elim,
        fun r i _ => congrFun (congrFun g r) i⟩
  have hr (u : P.Grid) : ((Λ.split P.R).symm (P.pack u)).1 = u.1.2 :=
    funext (P.pack_R u)
  simp only [submatrix_apply,lift_apply,hr,he,matKron,Matrix.one_apply]
  split_ifs <;> simp_all only [mul_one,mul_zero,zero_mul,one_mul] <;> tauto

theorem layer_cost (H : Λ.Local R b) (hd : 1 ≤ d) (hb : 0 ≤ b) (hl : P.Locality R)
    (S : Λ.Region) (hs : ∀ Z : Λ.Region, Λ.InRange Z R → ¬ Z ⊆ P.L → ¬ Z ⊆ P.R →
      ∃ x ∈ S, x ∈ Z) :
    Net.LayerCost (H.E.relabel P.pack) (siteCost D d R * (S.card*b)) := by
  classical
  let ls := univ.filter (fun Z : Λ.Region => Z ⊆ P.L)
  let t := univ.filter (fun Z : Λ.Region => ¬ Z ⊆ P.L)
  let rs := t.filter (fun Z => Z ⊆ P.R)
  let s := t.filter (fun Z => ¬ Z ⊆ P.R)
  obtain ⟨F,hF⟩ := supported_energy H P.L ls (fun _ h => (mem_filter.mp h).2)
  obtain ⟨G,hG⟩ := supported_energy H P.R rs (fun _ h => (mem_filter.mp h).2)
  have he : H.E.mat = Λ.lift P.L F.mat + Λ.lift P.R G.mat + ∑ Z ∈ s,H.term Z := by
    rw [H.total,← hF,← hG,add_assoc]
    have e : (∑ Z ∈ rs,H.term Z) + ∑ Z ∈ s,H.term Z = ∑ Z ∈ t,H.term Z :=
      sum_filter_add_sum_filter_not t _ _
    rw [e]
    exact (sum_filter_add_sum_filter_not univ (fun Z => Z ⊆ P.L) H.term).symm
  have he' : (H.E.relabel P.pack).mat - (Net.exterior P.slabs F G).mat =
      (∑ Z ∈ s,H.term Z).submatrix P.pack P.pack := by
    rw [Energy.relabel_mat, he, submatrix_add,submatrix_add,Net.exterior_mat]
    simp only [Pi.add_apply,pack_lift_L,pack_lift_R]
    ext i j
    simp [matKron,add_mul]
  have h := P.perturbation H hd hl S s (by
    intro Z hz hn
    obtain ⟨ht,hr⟩ := mem_filter.mp hz
    exact hs _ (H.range _ hn) (mem_filter.mp ht).2 hr)
  refine ⟨F,G,?_⟩
  rw [he']
  have hc : 1 ≤ siteCost D d R := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd') (one_le_pow₀ hd')
  exact ⟨h.1,h.2.trans (le_mul_of_one_le_left (by positivity) hc)⟩

end Zones
end JointAreaLaws.Box
