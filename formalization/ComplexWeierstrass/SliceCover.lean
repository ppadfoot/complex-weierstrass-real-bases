import ComplexWeierstrass.ThinSlabs

/-! Covering a section at a level of bounded density. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

theorem UpperBox.dimH_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : Set X} {d : ℝ} (hd : 0 ≤ d) (H : UpperBox T d) : dimH T ≤ ENNReal.ofReal d := by
  by_contra! h
  obtain ⟨u,hu,hdu,hu'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  obtain ⟨s,hs,hs'⟩ := exists_between (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd |>.mp hdu)
  obtain ⟨t,ht,ht'⟩ := exists_between hs'
  have near : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨r,⟨hr,hr'⟩,⟨n,hc,hn⟩,lower⟩ :=
    (near.and ((H s hs).and (lowerBox_of_dimH hu'.le t (by linarith) ht'))).exists
  exact (Real.rpow_lt_rpow_of_exponent_gt hr hr' (neg_lt_neg ht)).not_ge
    ((lower n hc).trans hn)

namespace Slicing
def Net (E : Set ℝ) (d : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ s : Finset ℝ,
    (∀ x ∈ E, ∃ y ∈ s, dist x y ≤ r) ∧ (s.card:ℝ) ≤ K*r^(-d)

theorem Net.cover {E : Set ℝ} {d : ℝ} (H : Net E d) : PowerCover E d := by
  obtain ⟨K,hK,H⟩ := H
  refine ⟨2,K,by norm_num,hK,fun r hr hr' => ?_⟩
  obtain ⟨s,hs,hc⟩ := H r hr hr'
  refine ⟨s,inferInstance,fun i => closedBall i.val r,?_,?_,by simpa using hc⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hs x hx
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  · intro i
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle_right x y i.val])

private theorem net_of_bound (E : Set ℝ) (r K : ℝ) (hr : 0 < r)
    (bound : ∀ s : Finset ℝ, ↑s ⊆ E → (s : Set ℝ).Pairwise (fun x y => r < dist x y) →
      (s.card:ℝ) ≤ K) :
    ∃ s : Finset ℝ, (∀ x ∈ E, ∃ y ∈ s, dist x y ≤ r) ∧ (s.card:ℝ) ≤ K := by
  classical
  let P (n : ℕ) := ∃ s : Finset ℝ, ↑s ⊆ E ∧
    (s : Set ℝ).Pairwise (fun x y => r < dist x y) ∧ s.card = n
  have P0 : P 0 := ⟨∅,by simp,by simp,rfl⟩
  obtain ⟨s,hs,hp,hc⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊K⌋₊) P0
  refine ⟨s,?_,bound s hs hp⟩
  intro x hx
  by_contra! h
  have xn : x ∉ s := by
    intro hxs
    have := h x hxs
    rw [dist_self] at this
    linarith
  have he : (↑(insert x s : Finset ℝ) : Set ℝ) ⊆ E := by
    rw [Finset.coe_insert];exact insert_subset hx hs
  have hi : (↑(insert x s : Finset ℝ) : Set ℝ).Pairwise (fun x y => r < dist x y) := by
    rw [Finset.coe_insert,Set.pairwise_insert]
    exact ⟨hp,fun y hy _ => ⟨h y hy,by rw [dist_comm]; exact h y hy⟩⟩
  have H := Nat.le_findGreatest (Nat.le_floor (bound _ he hi))
    (show P (insert x s).card from ⟨_,he,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem xn] at H
  omega

private theorem density {ν : Measure ℝ} [IsProbabilityMeasure ν] {a : ℝ}
    (h : RegularLevel ν a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ν (closedBall a r) ≤ ENNReal.ofReal (C*r) := by
  obtain ⟨B,hB,H⟩ := h
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhdsWithin_iff.mp H
  refine ⟨max B ε⁻¹,lt_max_of_lt_left hB,fun r hr => ?_⟩
  rcases lt_or_ge r ε with hs|hs
  · rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    refine ENNReal.ofReal_le_ofReal ((h ⟨?_,hr⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le))
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
      ((one_le_inv_mul₀ hε).mpr hs |>.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)))

abbrev times := Icc (0:ℝ) 1

instance time_prob : IsProbabilityMeasure (volume.restrict times) :=
  ⟨by simp [times]⟩

private theorem piece_length {x r : ℝ} (hx : x ∈ times) (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (r/2) ≤ volume (closedBall x (r/2) ∩ times) := by
  rw [times,Real.closedBall_eq_Icc,Icc_inter_Icc,Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  rw [le_sub_iff_add_le,le_min_iff,add_max]
  constructor <;> apply max_le <;> linarith [hx.1,hx.2]

theorem time_net {l : ℝ → ℝ} (hl : Continuous l) {a α C : ℝ} (hC : 0 < C) (hα : 0 < α)
    (holder : ∀ x y, |x-y| ≤ 1 → dist (l x) (l y) ≤ C*|x-y|^α)
    (reg : RegularLevel ((volume.restrict times).map l) a) :
    Net {x | x ∈ times ∧ l x = a} (1-α) := by
  let : IsProbabilityMeasure ((volume.restrict times).map l) :=
    Measure.isProbabilityMeasure_map hl.measurable.aemeasurable
  obtain ⟨B,hB,H⟩ := density reg
  refine ⟨2*B*C,by positivity,fun r hr hr' => net_of_bound _ _ _ hr ?_⟩
  intro s sub sep
  let J (x : ℝ) := closedBall x (r/2) ∩ times
  have dis : (s : Set ℝ).PairwiseDisjoint J := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro w hw hw'
    have h₁ : dist w x ≤ r/2 := hw.1
    have h₂ : dist w y ≤ r/2 := hw'.1
    linarith [sep hx hy hxy,dist_triangle_left x y w]
  have contained : (⋃ x ∈ s, J x) ⊆ l ⁻¹' closedBall a (C*r^α) ∩ times := by
    intro w hw
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hw
    have e : l x = a := (sub hx).2
    refine ⟨?_,h.2⟩
    rw [mem_preimage,mem_closedBall,← e]
    have hrx : |w-x| ≤ r := by
      rw [← Real.dist_eq]
      exact (mem_closedBall.mp h.1).trans (by linarith)
    exact (holder w x (hrx.trans hr')).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hrx hα.le) hC.le)
  have he := H (C*r^α) (by positivity)
  rw [Measure.map_apply hl.measurable measurableSet_closedBall,
    Measure.restrict_apply' measurableSet_Icc] at he
  have count := (measure_mono contained).trans he
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_closedBall.inter measurableSet_Icc)] at count
  have h := (Finset.card_nsmul_le_sum s (fun x => volume (J x)) (ENNReal.ofReal (r/2))
    (fun x hx => piece_length (sub hx).1 hr hr')).trans count
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [neg_sub, Real.rpow_sub hr,Real.rpow_one,← mul_div_assoc,le_div_iff₀ hr]
  linarith

end Slicing
end ComplexWeierstrass
