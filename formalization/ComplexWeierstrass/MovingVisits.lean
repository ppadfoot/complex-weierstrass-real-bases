import Takagi.ErgodicAverages
import Mathlib.Analysis.SpecificLimits.FloorPow

/-! Interpolating a moving observation by visits to a positive-measure set. -/
noncomputable section
namespace ComplexWeierstrass.Return
open MeasureTheory Set Filter Takagi
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {A : Set X} {x : X} {r c : ℝ}

omit [MeasurableSpace X] in
theorem scaled_sum {f : X → ℝ} (H : Tendsto (fun n => timeMean T f n x) atTop (𝓝 c))
    (hr : 0 < r) :
    Tendsto (fun n : ℕ => birkhoffSum T f ⌊r*n⌋₊ x / n) atTop (𝓝 (c*r)) := by
  have ha := tendsto_nat_floor_mul_atTop r hr
  have hb : Tendsto (fun n : ℕ => r*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hr
  have he := (tendsto_nat_floor_div_atTop.comp hb).mul_const r
  rw [one_mul] at he
  apply ((H.comp ha).mul he).congr'
  filter_upwards [ha.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hn'
  have hp : (0:ℝ) < ⌊r*n⌋₊ := by exact_mod_cast hn
  have ht : (0:ℝ) < n := by exact_mod_cast hn'
  simp only [Function.comp_apply,timeMean]
  field_simp

omit [MeasurableSpace X] in
theorem frequent_windows (hc : 0 < c)
    (H : Tendsto (fun n => timeMean T (A.indicator (1 : X → ℝ)) n x) atTop (𝓝 c))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, a*n < j ∧ (j:ℝ) < b*n ∧ T^[j] x ∈ A := by
  obtain ⟨d,hd,hd'⟩ := exists_between hab
  have hp := ha.trans hd
  have hi := scaled_sum H hp
  have hj := scaled_sum H (hp.trans hd')
  have he : ∀ᶠ n : ℕ in atTop, 1 < (d-a)*n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hd)).eventually (eventually_gt_atTop _)
  filter_upwards [hi.eventually_lt hj (mul_lt_mul_of_pos_left hd' hc), he] with n hn hn'
  have le : ⌊d*n⌋₊ ≤ ⌊b*n⌋₊ := Nat.floor_mono (by gcongr)
  by_contra! h
  have hz : ∑ j ∈ Finset.Ico ⌊d*n⌋₊ ⌊b*n⌋₊, A.indicator (1 : X → ℝ) (T^[j] x) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hj
    have hu : (⌊d*n⌋₊ : ℝ) ≤ j := by exact_mod_cast h₁
    have hv : (j:ℝ) < ⌊b*n⌋₊ := by exact_mod_cast h₂
    exact indicator_of_notMem (h j (by linarith [Nat.lt_floor_add_one (d*n)])
      (hv.trans_le (Nat.floor_le (mul_nonneg (hp.trans hd').le (Nat.cast_nonneg _))))) _
  have eq := Finset.sum_range_add_sum_Ico
    (fun j => A.indicator (1 : X → ℝ) (T^[j] x)) le
  rw [hz,add_zero] at eq
  simp only [birkhoffSum,eq,lt_self_iff_false] at hn

theorem uniform_tail {F : ℕ → X → ℝ} {D : Set ℝ}
    (m : ∀ n, Measurable (F n)) (hD : MeasurableSet D)
    (h : ∀ᵐ z ∂μ, ∀ᶠ n in atTop, F n z ∈ D) :
    ∃ B : Set X, MeasurableSet B ∧ 0 < μ B ∧ ∃ N : ℕ, ∀ z ∈ B, ∀ j ≥ N, F j z ∈ D := by
  let B (N : ℕ) := ⋂ j, ⋂ (_ : N ≤ j), F j ⁻¹' D
  have good : ∀ᵐ z ∂μ, z ∈ ⋃ N, B N := by
    filter_upwards [h] with z hz
    obtain ⟨N,hN⟩ := eventually_atTop.1 hz
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => hN j hj⟩
  have pos : ∃ N, 0 < μ (B N) := by
    by_contra! no
    have hz := measure_iUnion_null (fun j => le_zero_iff.mp (no j))
    exact (good.and (ae_iff.mpr (by simp only [not_not, ofPred_mem_eq]; exact hz) : ∀ᵐ z ∂μ, z ∉ ⋃ N, B N)).exists.elim
      fun _ hh => hh.2 hh.1
  obtain ⟨N,hN⟩ := pos
  exact ⟨B N,MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => m j hD,
    hN,N,fun _ hz j hj => mem_iInter.mp (mem_iInter.mp hz j) hj⟩


variable {F : ℕ → X → ℝ} {L : ℝ}

theorem moving_between (erg : Ergodic T μ) (m : ∀ n, Measurable (F n))
    (lim : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 L)) (p : 0 < L)
    (mono : ∀ z, MonotoneOn (fun n : ℕ => n * F n (T^[n] z)) (Ioi 0))
    {a b : ℝ} (ha : a < L) (hb : L < b) :
    ∀ᵐ z ∂μ, ∀ᶠ n in atTop, F n (T^[n] z) ∈ Ioo a b := by
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt ha p)
  obtain ⟨v,hv,hv'⟩ := exists_between hb
  obtain ⟨ha',pu⟩ := max_lt_iff.mp hu
  have pv := p.trans hv
  obtain ⟨r,hr,hr'⟩ := exists_between
    (max_lt ((div_lt_iff₀ pu).mpr (by simpa using ha')) zero_lt_one)
  obtain ⟨s,hs,hs'⟩ := exists_between (show 1 < b/v from (lt_div_iff₀ pv).mpr (by simpa using hv'))
  obtain ⟨hru,pr⟩ := max_lt_iff.mp hr
  have h₁ := (div_lt_iff₀ pu).mp hru
  have h₂ := (lt_div_iff₀ pv).mp hs'
  obtain ⟨A,mA,pA,N,g⟩ := uniform_tail m measurableSet_Ioo
    (lim.mono fun _ hz => hz.eventually (Ioo_mem_nhds hu' hv))
  have hi := ergodic_timeMean erg ((measurable_const (a:=(1:ℝ))).indicator mA)
    ((integrable_const _).indicator mA)
  change ∀ᵐ z ∂μ, Tendsto (fun n => timeMean T (A.indicator (1 : X → ℝ)) n z)
    atTop (𝓝 (∫ x, A.indicator 1 x ∂μ)) at hi
  rw [integral_indicator_one mA] at hi
  have pp := ENNReal.toReal_pos pA.ne' (measure_ne_top μ _)
  filter_upwards [hi] with z hz
  have rn := tendsto_natCast_atTop_atTop.const_mul_atTop pr
  filter_upwards [frequent_windows pp hz pr hr',frequent_windows pp hz zero_lt_one hs,
    rn.eventually (eventually_ge_atTop (N:ℝ)),eventually_ge_atTop N,eventually_gt_atTop 0]
    with n hn hm hN hN' hn'
  obtain ⟨i,hi,hi',hA⟩ := hn
  obtain ⟨j,hj,hj',hA'⟩ := hm
  rw [one_mul] at hi' hj
  have i₁ : i < n := by exact_mod_cast hi'
  have j₁ : n < j := by exact_mod_cast hj
  have i₂ : N ≤ i := by exact_mod_cast hN.trans hi.le
  have lo := (g _ hA i i₂).1
  have up := (g _ hA' j (hN'.trans j₁.le)).2
  have n₀ : (0:ℝ) < n := by exact_mod_cast hn'
  constructor
  · apply (mul_lt_mul_iff_right₀ n₀).mp
    calc
      _ < n * (r*u) := mul_lt_mul_of_pos_left h₁ n₀
      _ = r*n*u := by ring
      _ < (i:ℝ)*u := mul_lt_mul_of_pos_right hi pu
      _ ≤ (i:ℝ)*F i (T^[i] z) := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg _)
      _ ≤ _ := mono z (show 0 < i by exact_mod_cast (mul_pos pr n₀).trans hi) hn' i₁.le
  · apply (mul_lt_mul_iff_right₀ n₀).mp
    calc
      _ ≤ (j:ℝ)*F j (T^[j] z) := mono z hn' (hn'.trans j₁) j₁.le
      _ ≤ (j:ℝ)*v := mul_le_mul_of_nonneg_left up.le (Nat.cast_nonneg _)
      _ < s*n*v := mul_lt_mul_of_pos_right hj' pv
      _ = n*(s*v) := by ring
      _ < _ := mul_lt_mul_of_pos_left h₂ n₀

theorem moving_limit (erg : Ergodic T μ) (m : ∀ n, Measurable (F n))
    (lim : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 L)) (p : 0 < L)
    (mono : ∀ z, MonotoneOn (fun n : ℕ => n * F n (T^[n] z)) (Ioi 0)) :
    ∀ᵐ z ∂μ, Tendsto (fun n => F n (T^[n] z)) atTop (𝓝 L) := by
  have B (a b : ℚ) : ∀ᵐ z ∂μ, (a:ℝ) < L → L < (b:ℝ) →
      ∀ᶠ n in atTop, F n (T^[n] z) ∈ Ioo (a:ℝ) (b:ℝ) := by
    by_cases h : (a:ℝ) < L ∧ L < (b:ℝ)
    · exact (moving_between erg m lim p mono h.1 h.2).mono fun _ hz _ _ => hz
    · exact .of_forall fun _ ha hb => (h ⟨ha,hb⟩).elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr (B a)] with z hz
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨a,h₁,h₂⟩ := exists_rat_btwn hl
    obtain ⟨b,hb⟩ := exists_rat_gt L
    exact (hz a b h₂ hb).mono fun _ h => h₁.trans h.1
  · intro l hl
    obtain ⟨b,h₁,h₂⟩ := exists_rat_btwn hl
    obtain ⟨a,ha⟩ := exists_rat_lt L
    exact (hz a b ha h₁).mono fun _ h => h.2.trans h₂

end ComplexWeierstrass.Return
