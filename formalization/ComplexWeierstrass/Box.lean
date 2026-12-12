import ComplexWeierstrass.Mass

/-! Two-sided box dimension via cardinalities of finite covers of bounded diameter. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X]

def MeshCover (T : Set X) (r : ℝ) (n : ℕ) : Prop :=
  ∃ c : Fin n → Set X, T ⊆ ⋃ i, c i ∧ ∀ i, ediam (c i) ≤ ENNReal.ofReal r

def LowerBox (T : Set X) (d : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s < d → ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ n : ℕ, MeshCover T r n → r ^ (-s) ≤ (n:ℝ)

def UpperBox (T : Set X) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∃ n : ℕ, MeshCover T r n ∧ (n:ℝ) ≤ r ^ (-s)

def BoxDimension (T : Set X) (d : ℝ) : Prop := LowerBox T d ∧ UpperBox T d

theorem PowerCover.upperBox {T : Set X} {d : ℝ} (H : PowerCover T d) : UpperBox T d := by
  obtain ⟨K,hK,small⟩ := H.small
  intro s hs
  have lim := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hs)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    lim.eventually (eventually_ge_atTop K)] with r hr h
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := small _ hr.1 hr.2.le
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,⟨fun i => c (e.symm i),?_,fun i => (hd _).le⟩,hN.trans ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact mem_iUnion.mpr ⟨e i,by simpa using hi⟩
  · apply (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.1.le (-d))).trans_eq
    rw [← Real.rpow_add hr.1,show d-s + -d = -s by ring]

/-- Every mesh cover at sufficiently small scales costs at least r^(-s)
whenever s is strictly below the Hausdorff dimension. -/
theorem lowerBox_of_dimH [MeasurableSpace X] [BorelSpace X] {T : Set X} {d : ℝ}
    (h : ENNReal.ofReal d ≤ dimH T) : LowerBox T d := by
  intro s hs hs'
  by_contra bad
  have freq : ∃ᶠ r : ℝ in 𝓝[>] 0, ∃ n : ℕ, MeshCover T r n ∧ (n:ℝ) < r^(-s) := by
    simpa only [not_forall, not_le,exists_prop] using (not_eventually.mp bad)
  obtain ⟨r,lim,H⟩ := exists_seq_forall_of_frequently freq
  choose n hn hc using H
  choose c cover diam using hn
  have zero : Tendsto (fun j => ENNReal.ofReal (r j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (lim.mono_right nhdsWithin_le_nhds)
  have cost := Measure.hausdorffMeasure_le_liminf_sum s T _ zero c
    (.of_forall diam) (.of_forall cover)
  have finite : μH[s] T ≤ 1 := by
    apply cost.trans
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [lim.eventually self_mem_nhdsWithin] with j hj
    have hr : 0 < r j := hj
    calc
      _ ≤ Fintype.card (Fin (n j)) • ENNReal.ofReal (r j) ^ s := by
        apply (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
          ENNReal.rpow_le_rpow (diam j i) hs).trans_eq
        rw [Finset.card_univ]
      _ = ENNReal.ofReal ((n j:ℝ)*(r j)^s) := by
        rw [nsmul_eq_mul,Fintype.card_fin,ENNReal.ofReal_rpow_of_nonneg hr.le hs,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
      _ ≤ 1 := by
        have h' := mul_le_mul_of_nonneg_right (hc j).le (Real.rpow_nonneg hr.le s)
        rw [← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero] at h'
        simpa using ENNReal.ofReal_le_ofReal h'
  have bound : dimH T ≤ (NNReal.mk s hs : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (finite.trans_lt ENNReal.one_lt_top).ne
  exact (not_lt_of_ge (h.trans bound)) (ENNReal.coe_lt_ofReal.mpr hs')

end ComplexWeierstrass
