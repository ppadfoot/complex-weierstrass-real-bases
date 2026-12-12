import ComplexWeierstrass.FreeAngles

/-! Uniform simultaneous returns, hence the two main dimension conclusions,
for every transcendental real base. -/
noncomputable section
namespace ComplexWeierstrass
open Weierstrass MeasureTheory Set Metric Filter Transfer
open scoped ENNReal NNReal Topology

local instance (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩

namespace Pair

private theorem powers {k x R r D : ℝ} (_hk : k < 2) (hx : 0 < x)
    (hR : 0 < R) (hr : 0 < r) (hD : 0 < D) (m : ℕ) (hm : k ≤ (2-k)*m)
    (h : r/x ≤ 1) :
    ENNReal.ofReal (4*(r/x)^(2-k))^m +
      m • ENNReal.ofReal (4*(D*r)^2/((R*x)^2*(r/x)^(2-k))) ≤
        ENNReal.ofReal ((4^m+(m:ℝ)*(4*D^2/R^2))*(r/x)^k) := by
  have hp := div_pos hr hx
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    mul_pow,← Real.rpow_mul_natCast hp.le,add_mul (4^m : ℝ)]
  apply ENNReal.ofReal_le_ofReal
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hp h hm) (by positivity)) (le_of_eq ?_)
  rw [Real.rpow_sub hp, Real.rpow_two]
  field_simp

private theorem concentration {b l k D : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (ht : Transcendental ℤ b) (hk : 0 < k) (hk' : k < 2) (hD : 0 < D) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, u ≠ 0 → ∀ r : ℝ, 0 < r → ∀ ω : PhaseTorus,
      phaseHaar b {z : phaseGroup b | ‖value b l u (ω+z.val)‖ ≤ D*r} ≤
        ENNReal.ofReal (B*r^k*|u|^(-(alpha b l*k))) := by
  let : IsProbabilityMeasure (phaseHaar b) := ⟨phaseHaar_univ b⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (k/(2-k))
  have hm' : k ≤ (2-k)*m := by linarith [(div_lt_iff₀ (sub_pos.mpr hk')).mp hm]
  obtain ⟨R,hR,active⟩ := exists_active_harmonics hb hl hl' m
  let B := 4^m+(m:ℝ)*(4*D^2/R^2)
  have hB : 1 ≤ B := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)).trans
    (le_add_of_nonneg_right (by positivity))
  refine ⟨B,zero_lt_one.trans_le hB,fun u hu r hr ω => ?_⟩
  let x := |u|^alpha b l
  have hx : 0 < x := Real.rpow_pos_of_pos (abs_pos.mpr hu) _
  have eq : B*r^k*|u|^(-(alpha b l*k)) = B*(r/x)^k := by
    unfold x
    rw [Real.rpow_neg (abs_nonneg _),Real.div_rpow hr.le (by positivity),
      ← Real.rpow_mul (abs_nonneg _),div_eq_mul_inv,mul_assoc]
  rw [eq]
  by_cases h : r/x ≤ 1
  · obtain ⟨i,hi⟩ := active u hu
    let S := Finset.Ico (i-(m:ℤ)) i
    have hc : S.card = m := by simp [S,Int.card_Ico]
    have H (j : ℤ) (hj : j ∈ insert i S) : R*x ≤ |amp b l u j| := by
      have hji : i-m ≤ j ∧ j ≤ i := by
        rcases Finset.mem_insert.mp hj with rfl|h'
        · omega
        · exact ⟨(Finset.mem_Ico.mp h').1,(Finset.mem_Ico.mp h').2.le⟩
      have he := hi (i-j).toNat (by omega)
      rw [show i-((i-j).toNat:ℤ)=j by omega] at he
      exact he
    have H' := band hb ht hl hl' u ω i S (by simp [S]) (mul_pos hR hx) H
      (show 0 < (r/x)^(2-k) by positivity) (mul_pos hD hr)
    rw [hc] at H'
    exact H'.trans (powers hk' hx hR hr hD m hm' h)
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
      (one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow (le_of_not_ge h) hk.le)))

private theorem time_weight {β : ℝ} (hβ : β < 1) :
    IntegrableOn (fun u : ℝ => |u|^(-β)) (Icc (-1) 1) := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
  apply intervalIntegrable_of_even (by simp)
  intro x hx
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mpr
  exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr (by linarith : -1 < -β)).congr_fun
    (fun t ht => by simp [abs_of_pos ht.1]) measurableSet_Ioo

theorem simultaneous {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (ht : Transcendental ℤ b) : Simultaneous b l (min 2 (1/alpha b l)) := by
  intro C hC h hh hh' ε hε
  obtain ⟨k,hk,hk'⟩ := exists_between hh'
  obtain ⟨B,hB,H⟩ := concentration hb hl hl' ht (hh.trans hk) (lt_min_iff.mp hk').1
    (by positivity : 0 < 2*C)
  have he : alpha b l*k < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (alpha_mem_Ioo hb hl hl').1).mp (lt_min_iff.mp hk').2
  let ν := volume.restrict (Icc (-1:ℝ) 1)
  let μ := phaseHaar b
  let : IsProbabilityMeasure μ := ⟨phaseHaar_univ b⟩
  let w (u : ℝ) := |u|^(-(alpha b l*k))
  have hi : Integrable w ν := time_weight he
  let D := ∫ u, w u ∂ν
  have hL : Tendsto (fun q : ℕ => B*D*(l^q)^(k-h)) atTop (𝓝 0) := by
    have H' := ((Real.continuous_rpow_const (sub_nonneg.mpr hk.le)).tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one ((inv_pos.mpr (zero_lt_one.trans hb)).trans hl).le hl')
    simpa only [Real.zero_rpow (sub_pos.mpr hk).ne',mul_zero, Function.comp_def] using
      H'.const_mul (B*D)
  filter_upwards [hL.eventually (gt_mem_nhds hε)] with q hq
  intro ω
  let r := l^q
  have hr : 0 < r := pow_pos ((inv_pos.mpr (zero_lt_one.trans hb)).trans hl) _
  let A := {z : phaseGroup b × ℝ | ‖value b l z.2 (ω+z.1.val)‖ ≤ 2*C*r}
  have ma : MeasurableSet A := by
    have mv := (value_meas b l).comp
      (show Measurable (fun z : phaseGroup b × ℝ => (ω+z.1.val,z.2)) from
        ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_snd).measurable)
    simp only [Function.comp_def] at mv
    exact measurableSet_le mv.norm measurable_const
  have lower (z : phaseGroup b) : volume (returns b l (ω+z.val) (C*r)) ≤ ν (Prod.mk z ⁻¹' A) := by
    unfold ν
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine measure_mono (fun u hu => ⟨?_,hu.1⟩)
    change ‖value b l u (ω+z.val)‖ ≤ 2*C*r
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    unfold value
    dsimp
    linarith [hu.2.1,hu.2.2]
  have upper : μ.prod ν A ≤ ENNReal.ofReal (B*D*r^k) := by
    rw [Measure.prod_apply_symm ma]
    refine (lintegral_mono_ae (g := fun u => ENNReal.ofReal (B*r^k*w u)) ?_).trans_eq ?_
    · have hzero : ∀ᵐ u ∂ν, u ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
      filter_upwards [hzero] with u hu
      exact H u hu r hr ω
    · have hw (u : ℝ) : 0 ≤ B*r^k*w u := by unfold w;positivity
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall hw),
        integral_const_mul]
      unfold D;congr 1;ring
  have hp := Real.rpow_pos_of_pos hr h
  have mark := meas_ge_le_lintegral_div (μ := μ)
    (measurable_measure_prodMk_left (ν := ν) ma).aemeasurable (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top
  rw [← Measure.prod_apply ma] at mark
  refine (measure_mono ?_).trans (mark.trans ((ENNReal.div_le_div_right upper _).trans ?_))
  · exact fun z hz => (le_of_lt hz).trans (lower z)
  · rw [← ENNReal.ofReal_div_of_pos hp,mul_div_assoc,← Real.rpow_sub hr]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hq)

end Pair


theorem graph_transcendental {b α : ℝ} (hb : 1 < b) (ht : Transcendental ℤ b)
    (ha : 0 < α) (ha1 : α < 1) (θ : ℕ → ℝ) :
    IntervalInput (track (curve b α θ)) (min (3-2*α) (1/α)) := by
  obtain ⟨hl,hl',he⟩ := subcritical_params hb ha ha1
  have H := Pair.simultaneous hb hl hl' ht
  rw [he] at H
  have eq : 1+(1-α)*min 2 (1/α) = min (3-2*α) (1/α) := by
    rw [mul_min_of_nonneg _ _ (sub_nonneg.mpr ha1.le),add_min]
    congr 1
    · ring
    · field_simp
      ring
  rw [← eq]
  exact transfer hb ha ha1 (by positivity) (scores hb hl hl' H) θ

theorem theoremA_transcendental {b a : ℝ} (hb : 1 < b) (ht : Transcendental ℤ b)
    (ha : 0 < a) (θ : ℕ → ℝ) {E : Set ℝ} (hE : Bornology.IsBounded E) (hp : volume E ≠ 0) :
    (a ≤ 1 → ∀ (g : ℝ → ℂ), LocallyLipschitz g →
      Dimensions (curve b a θ + g) E (min 2 (1/a)) ∧
      Dimensions (track (curve b a θ + g)) E (min (3-2*a) (1/a))) ∧
    (1 < a → Dimensions (curve b a θ) E 1 ∧ Dimensions (track (curve b a θ)) E 1) := by
  refine ⟨?_,fun h => smooth_dimensions hb h θ hE hp⟩
  intro ha1 g hg
  rcases ha1.eq_or_lt with rfl|h
  · have H := critical_dimensions hb θ hg hE hp
    norm_num at H ⊢
    exact H
  · exact rough_of_unperturbed_graph hb ha h θ hE hp
      ((graph_transcendental hb ht ha h θ).restrict
        (continuous_id.prodMk (continuous_curve hb ha θ)) hE hp) hg

theorem theoremB_transcendental {b a : ℝ} (hb : 1 < b) (ht : Transcendental ℤ b)
    (ha : 0 < a) (ha' : a < 1/2) :
    ∃ E : Set ℝ, IsCompact E ∧ E ⊆ Icc (0:ℝ) 1 ∧
      dimH E = ENNReal.ofReal (1-a) ∧ BoxDimension E (1-a) ∧
      dimH (plusCurve b a '' E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (plusCurve b a '' E) (2-2*a) ∧
      dimH (spaceGraph (plusCurve b a) E) = ENNReal.ofReal (2-2*a) ∧
      BoxDimension (spaceGraph (plusCurve b a) E) (2-2*a) := by
  have h1 : a < 1 := by linarith
  obtain ⟨C,hC,hh⟩ := plus_holder hb ha h1
  have hp : volume (Icc (0:ℝ) 1) ≠ 0 := by simp
  have h := (theoremA_transcendental hb ht ha 0 (isBounded_Icc _ _) hp).1 h1.le _
    firstWave_lipschitz.neg
  have he : min (3-2*a) (1/a) = 3-2*a :=
    min_eq_left ((le_div_iff₀ ha).mpr (by
      nlinarith [mul_pos (show 0 < 1-2*a by linarith) (show 0 < 1-a by linarith)]))
  rw [he] at h
  exact compact_section ha h1 hC
    ((continuous_curve hb ha 0).sub firstWave_lipschitz.continuous) hh h.2.2.2.smallBalls

def AlgebraicGraphInput : Prop :=
  ∀ b a : ℝ, 1 < b → IsAlgebraic ℤ b → 0 < a → a < 1 → ∀ θ : ℕ → ℝ,
    IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a))

theorem both_iff_algebraic : TheoremA ∧ TheoremB ↔ AlgebraicGraphInput := by
  rw [both_iff_rough_graph]
  refine ⟨fun h b a hb _ => h b a hb,?_⟩
  intro h b a hb ha ha1 θ
  by_cases ht : IsAlgebraic ℤ b
  · exact h b a hb ht ha ha1 θ
  · exact graph_transcendental hb ht ha ha1 θ

end ComplexWeierstrass
