import ComplexWeierstrass.Physical
import ComplexWeierstrass.Slicing

/-! Uniform occupation in probability for simultaneous returns implies
the full pair of dimension theorems. All cutoffs act on both coordinates. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

local instance (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩

def Simultaneous (b l s : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ h : ℝ, 0 < h → h < s → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ q : ℕ in atTop, ∀ ω : PhaseTorus,
      phaseHaar b {z : phaseGroup b | ENNReal.ofReal ((l^q)^h) <
        volume (returns b l (ω+z.val) (C*l^q))} ≤ ENNReal.ofReal ε

/-- Scalar continuity argument adapted from Weierstrass.EntropyCutoff. -/
private theorem continuous_harmonicCos : Continuous harmonicCos := by
  apply (isQuotientMap_quotient_mk' (s := QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1:ℝ)))).continuous_iff.mpr
  change Continuous (fun t : ℝ ↦ harmonicCos (t : AddCircle (1:ℝ)))
  simp_rw [harmonicCos_coe]
  fun_prop

def cropTime (u : ℝ) := max (-1) (min u 1)

theorem continuous_cropped_increment {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) :
    Continuous (fun p : PhaseTorus × ℝ ↦ circleIncrement b l p.1 (cropTime p.2)) := by
  let τ (p : PhaseTorus × ℝ) := cropTime p.2
  let Z (p : PhaseTorus × ℝ) (j : ℤ) : ℝ := AddCircle.equivIco 1 0 (p.1 j)
  let F (j : ℤ) (p : PhaseTorus × ℝ) := incrementTerm b l (Z p) (τ p) j
  have hτ : Continuous τ := by dsimp [τ,cropTime]; fun_prop
  have ht (p : PhaseTorus × ℝ) : |τ p| ≤ 1 := by simp [τ,cropTime,abs_le]
  have hb₀ := zero_lt_one.trans hb
  have hl₀ := (inv_pos.mpr hb₀).trans hl
  have hbl := (inv_lt_iff_one_lt_mul₀' hb₀).mp hl
  have cterm (j : ℤ) : Continuous (F j) := by
    have e (p : PhaseTorus × ℝ) : F j p = l^j *
        (harmonicCos (p.1 j + ↑(b^j*τ p)) - harmonicCos (p.1 j)) := by
      have he : ((Z p j) : AddCircle (1:ℝ)) = p.1 j := AddCircle.coe_equivIco
      rw [← he, ← AddCircle.coe_add,harmonicCos_coe,harmonicCos_coe]
      rfl
    rw [funext e]
    have hj := (continuous_apply j).comp (continuous_fst (X:=PhaseTorus) (Y:=ℝ))
    have hq : Continuous (fun p : PhaseTorus × ℝ ↦ (↑(b^j*τ p) : AddCircle (1:ℝ))) :=
      continuous_quotient_mk'.comp (continuous_const.mul hτ)
    exact continuous_const.mul ((continuous_harmonicCos.comp (hj.add hq)).sub
      (continuous_harmonicCos.comp hj))
  let major (j : ℤ) := if 0 ≤ j then 2*l^j else 2*Real.pi*(b*l)^j
  have hmajor : Summable major := by
    apply Summable.of_nat_of_neg_add_one
    · simpa [major] using (summable_geometric_of_lt_one hl₀.le hl').mul_left 2
    · have hh := (summable_geometric_of_lt_one (inv_pos.mpr (mul_pos hb₀ hl₀)).le
        (inv_lt_one_of_one_lt₀ hbl)).mul_left (2*Real.pi*(b*l)⁻¹)
      convert! hh using 1
      funext n
      dsimp only [major]
      rw [if_neg (by omega), show -(↑n+1 : ℤ) = -((n+1:ℕ):ℤ) by omega,
        zpow_neg,zpow_natCast,← inv_pow,pow_succ]
      ring
  have bound (j : ℤ) (p : PhaseTorus × ℝ) : ‖F j p‖ ≤ major j := by
    by_cases hj : 0 ≤ j
    · simpa [F,major,hj] using incrementTerm_bound b l hl₀ (Z p) (τ p) j
    · calc
        _ ≤ (2*Real.pi*|τ p|) * (b*l)^j := incrementTerm_lipschitz b l hb₀ hl₀ (Z p) (τ p) j
        _ ≤ (2*Real.pi*1)*(b*l)^j := by gcongr; exact ht p
        _ = major j := by simp [major,hj]
  exact continuous_tsum cterm hmajor bound


theorem continuous_offset : Continuous offset := by
  apply continuous_pi
  exact fun i => (continuous_apply i).sub continuous_const

private def height (b l : ℝ) (V : PhaseTorus) (u : ℝ) :=
  max |circleIncrement b l V (cropTime u)| |circleIncrement b l (offset V) (cropTime u)|

private def cut (b l r : ℝ) (V : PhaseTorus) (u : ℝ) :=
  max 0 (min 1 (2-height b l V u/r))

def avg (b l r : ℝ) (V : PhaseTorus) :=
  ∫ u in Icc (-1:ℝ) 1, cut b l r V u

private theorem cut_cont {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (r : ℝ) :
    Continuous (Function.uncurry (cut b l r)) := by
  have H := continuous_cropped_increment hb hl hl'
  have ht : Continuous (Function.uncurry (height b l)) :=
    H.abs.max (H.comp ((continuous_offset.comp continuous_fst).prodMk continuous_snd)).abs
  exact continuous_const.max (continuous_const.min (continuous_const.sub (ht.div_const _)))

theorem smooth_test (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (F : ℝ → ℝ) (hF : Measurable F) (g : ℝ → ℝ) (hg : Integrable g μ)
    (eq : ∀ x, g x = max 0 (min 1 (2-F x/r))) :
    μ {x | F x ≤ r} ≤ ENNReal.ofReal (∫ x, g x ∂μ) ∧
    ENNReal.ofReal (∫ x, g x ∂μ) ≤ μ {x | F x ≤ 2*r} := by
  let A (t : ℝ) := {u | F u ≤ t}
  have ma (t : ℝ) : MeasurableSet (A t) := measurableSet_le hF measurable_const
  have hi (t : ℝ) : Integrable ((A t).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator (ma t)
  have he (t : ℝ) : μ (A t) = ENNReal.ofReal (∫ x, (A t).indicator (fun _ => (1:ℝ)) x ∂μ) := by
    rw [integral_indicator (ma _),setIntegral_const,smul_eq_mul,mul_one,Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  constructor
  · rw [he r]
    apply ENNReal.ofReal_le_ofReal
    apply integral_mono (hi r) hg
    intro x
    rw [eq]
    by_cases h : x ∈ A r
    · rw [indicator_of_mem h]
      exact le_max_of_le_right (le_min le_rfl (by linarith [(div_le_one hr).mpr (show F x ≤ r from h)]))
    · rw [indicator_of_notMem h]
      exact le_max_left _ _
  · rw [he (2*r)]
    apply ENNReal.ofReal_le_ofReal
    apply integral_mono hg (hi _)
    intro x
    rw [eq]
    by_cases h : x ∈ A (2*r)
    · rw [indicator_of_mem h]
      exact max_le zero_le_one (min_le_left _ _)
    · rw [indicator_of_notMem h]
      exact max_le le_rfl ((min_le_right _ _).trans
        (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (le_of_not_ge h))))

theorem sandwich {b l r : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hr : 0 < r)
    (V : PhaseTorus) :
    volume (returns b l V r) ≤ ENNReal.ofReal (avg b l r V) ∧
    ENNReal.ofReal (avg b l r V) ≤ volume (returns b l V (2*r)) := by
  let I := Icc (-1:ℝ) 1
  let μ := volume.restrict I
  let A (t : ℝ) := {u | height b l V u ≤ t}
  have hh : Measurable (height b l V) := by
    have H := continuous_cropped_increment hb hl hl'
    have h₁ := H.comp (show Continuous (fun x : ℝ => (V,x)) from continuous_const.prodMk continuous_id)
    have h₂ := H.comp (show Continuous (fun x : ℝ => (offset V,x)) from continuous_const.prodMk continuous_id)
    unfold height
    simpa only [Function.comp_def] using (h₁.abs.max h₂.abs).measurable
  have ma (t : ℝ) : MeasurableSet (A t) := measurableSet_le hh measurable_const
  have iden (t : ℝ) : μ (A t) = volume (returns b l V t) := by
    unfold μ
    rw [Measure.restrict_apply (ma t)]
    congr 1
    ext x
    rw [Set.mem_inter_iff,and_comm]
    by_cases h : x ∈ I
    · change (x ∈ I ∧ height b l V x ≤ t) ↔ x ∈ I ∧ _
      simp only [height,cropTime,min_eq_left h.2,max_eq_right h.1,max_le_iff]
    · exact iff_of_false (fun h' => h h'.1) (fun h' => h h'.1)
  have hc : Continuous (cut b l r V) := by
    have H := (cut_cont hb hl hl' r).comp
      (show Continuous (fun x : ℝ => (V,x)) from continuous_const.prodMk continuous_id)
    simpa only [Function.comp_def,Function.uncurry_def] using H
  have hi : Integrable (cut b l r V) μ := hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [← iden r,← iden (2*r)]
  exact smooth_test μ hr (height b l V) hh (cut b l r V) hi (fun _ => rfl)

theorem continuous_avg {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (r : ℝ) : Continuous (avg b l r) :=
  continuous_parametric_integral_of_continuous (μ := volume) (cut_cont hb hl hl' r) isCompact_Icc

private theorem avg_le {b l r : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hr : 0 < r) (V : PhaseTorus) : avg b l r V ≤ 2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
  refine (sandwich hb hl hl' hr V).2.trans ((measure_mono
    (show returns b l V (2*r) ⊆ Icc (-1:ℝ) 1 from fun _ hx => hx.1)).trans_eq ?_)
  rw [Real.volume_Icc]
  norm_num

set_option maxHeartbeats 600000 in
theorem score_test {b l s : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (R : PhaseTorus → ℝ → Set ℝ) (A₀ : ℝ → PhaseTorus → ℝ)
    (cont : ∀ r, Continuous (A₀ r))
    (bounds : ∀ r, 0 < r → ∀ V, volume (R V r) ≤ ENNReal.ofReal (A₀ r V) ∧
      ENNReal.ofReal (A₀ r V) ≤ volume (R V (2*r)))
    (upper : ∀ r, 0 < r → ∀ V, A₀ r V ≤ 2)
    (H : ∀ C : ℝ, 0 < C → ∀ h : ℝ, 0 < h → h < s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ q : ℕ in atTop, ∀ ω : PhaseTorus,
        phaseHaar b {z : phaseGroup b | ENNReal.ofReal ((l^q)^h) <
          volume (R (ω+z.val) (C*l^q))} ≤ ENNReal.ofReal ε) :
    ∀ C : ℝ, 0 < C → ∀ u : ℝ, 0 < u → u < s →
    ∃ q : ℕ, 0 < q ∧ ∃ f : C(PhaseTorus,ℝ),
      (∀ V, volume (R V (C*l^q)) ≤ ENNReal.ofReal (Real.exp (-f V)/4)) ∧
      ∀ ω : PhaseTorus, q*u*(-Real.log l) ≤ ∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b := by
  intro C hC u hu hu'
  obtain ⟨h,huh,hh⟩ := exists_between hu'
  have hh0 := hu.trans huh
  have hl₀ := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have hL := neg_pos.mpr (Real.log_neg hl₀ hl')
  let ε := (h-u)/(2*h)
  have he : 0 < ε := div_pos (sub_pos.mpr huh) (by positivity)
  have gap : 0 < (h-u-ε*h)*(-Real.log l) := by
    refine mul_pos ?_ hL
    have e : ε*h = (h-u)/2 := by unfold ε; field_simp
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H (2*C) (by positivity) h hh0 hh ε he)
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.log 8 / ((h-u-ε*h)*(-Real.log l)))
  let q := N+m+1
  have hq : 0 < q := by unfold q;omega
  have big := (div_lt_iff₀ gap).mp (hm.trans_le (show (m:ℝ) ≤ q from
    Nat.cast_le.mpr (by unfold q;omega)))
  let r := C*l^q
  let c := (l^q)^h
  have hr : 0 < r := by unfold r;positivity
  have hc : 0 < c := by unfold c;positivity
  have hc1 : c ≤ 1 := Real.rpow_le_one (by positivity) (pow_le_one₀ hl₀.le hl'.le) hh0.le
  let A := A₀ r
  have hA : Continuous A := cont r
  let g (V : PhaseTorus) := -Real.log (4*max c (A V))
  have pos (V : PhaseTorus) : 0 < 4*max c (A V) :=
    mul_pos (by norm_num) (hc.trans_le (le_max_left _ _))
  have hg : Continuous g := (Continuous.log
    (continuous_const.mul (continuous_const.max hA)) (fun V => (pos V).ne')).neg
  refine ⟨q,hq,⟨g,hg⟩,fun V => ?_,fun ω => ?_⟩
  · refine (bounds r hr V).1.trans (ENNReal.ofReal_le_ofReal ?_)
    change A V ≤ Real.exp (-g V)/4
    unfold g
    rw [neg_neg,Real.exp_log (pos V)]
    linarith [le_max_right c (A V)]
  · let μ := phaseHaar b
    let : IsProbabilityMeasure μ := ⟨phaseHaar_univ b⟩
    let B := {z : phaseGroup b | c < A (ω+z.val)}
    have mB : MeasurableSet B := measurableSet_lt measurable_const
      (hA.comp (continuous_const.add continuous_subtype_val)).measurable
    have small : μ B ≤ ENNReal.ofReal ε := by
      refine (measure_mono ?_).trans (hN q (by unfold q;omega) ω)
      intro z hz
      have h' : c < A (ω+z.val) := hz
      have e : 2*r = 2*C*l^q := by unfold r;ring
      rw [← e]
      exact ((ENNReal.ofReal_lt_ofReal_iff (hc.trans h')).mpr h').trans_le
        (bounds r hr _).2
    have hmass : 1-ε ≤ μ.real Bᶜ := by
      rw [measureReal_compl mB,probReal_univ]
      have hsmall := ENNReal.toReal_mono ENNReal.ofReal_ne_top small
      rw [ENNReal.toReal_ofReal he.le] at hsmall
      unfold Measure.real
      linarith
    let D := q*h*(-Real.log l)
    have hD : 0 ≤ D := by unfold D;positivity
    have low : (Bᶜ.indicator (fun _ => D)) - (fun _ => Real.log 8) ≤
        (fun z : phaseGroup b => g (ω+z.val)) := by
      intro z
      simp only [Pi.sub_apply]
      by_cases hz : z ∈ B
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hz),zero_sub]
        apply neg_le_neg
        apply Real.log_le_log (pos _)
        have hi : A (ω+z.val) ≤ 2 := upper r hr _
        linarith [max_le (by linarith : c ≤ 2) hi]
      · rw [indicator_of_mem (mem_compl hz)]
        unfold g
        rw [max_eq_left (le_of_not_gt (show ¬c < A (ω+z.val) from hz)),
          Real.log_mul (by norm_num) hc.ne']
        unfold c D
        rw [Real.log_rpow (pow_pos hl₀ _),Real.log_pow]
        linarith [Real.log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 8)]
    have hi := (integrable_const D (μ := μ)).indicator mB.compl
    have hg' : Continuous (fun z : phaseGroup b => g (ω+z.val)) :=
      hg.comp (continuous_const.add continuous_subtype_val)
    have e := integral_mono (hi.sub (integrable_const _))
      (hg'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) low
    simp only [Pi.sub_apply] at e
    rw [integral_sub hi (integrable_const _),integral_indicator mB.compl, setIntegral_const,
      integral_const,probReal_univ,smul_eq_mul,smul_eq_mul,one_mul] at e
    refine le_trans ?_ e
    have hs := mul_le_mul_of_nonneg_right hmass hD
    unfold D at *
    linarith


theorem scores {b l s : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (H : Simultaneous b l s) : Scores b l s := by
  exact score_test hb hl hl' (returns b l) (avg b l)
    (fun r => continuous_parametric_integral_of_continuous
      (μ := volume) (cut_cont hb hl hl' r) isCompact_Icc)
    (fun _ => sandwich hb hl hl') (fun _ => avg_le hb hl hl') H

def SimultaneousInput : Prop :=
  ∀ b α : ℝ, 1 < b → 0 < α → α < 1 → Simultaneous b (b^(-α)) (min 2 (1/α))

theorem main_of_simultaneous (H : SimultaneousInput) : TheoremA ∧ TheoremB := by
  apply both_iff_rough_graph.mpr
  apply rough_graph
  intro b α hb ha ha1
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  exact scores hb hl hl' (H b α hb ha ha1)

end ComplexWeierstrass.Transfer
