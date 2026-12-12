import ComplexWeierstrass.Escape
import Weierstrass.TranscendentalEstimate

/-! A planar small-ball bound with two independently rotatable terms. -/
noncomputable section
namespace ComplexWeierstrass.Pair
open Weierstrass MeasureTheory Set Metric
open scoped ENNReal Topology
abbrev Angle := AddCircle (1:ℝ)

theorem wave_add (s t : Angle) : wave (s+t) = wave s * wave t := by
  simp only [wave,AddCircle.toCircle_add,Circle.coe_mul]

theorem wave_unit (s : Angle) : ‖wave s‖ = 1 := Circle.norm_coe _

theorem wave_re (s : Angle) : (wave s).re = harmonicCos s := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [harmonicCos_coe]
  exact Weierstrass.CriticalRay.angleCos_coe _

theorem wave_coe (x : ℝ) :
    wave ↑x = Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I) := by
  rw [wave,AddCircle.toCircle_apply_mk,div_one]
  rfl

theorem norm_pair (a b : ℝ) (s : Angle) :
    ‖(a:ℂ)+b*wave s‖^2 = a^2+b^2+2*a*b*harmonicCos s := by
  have hw : (wave s).re^2+(wave s).im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply, Complex.normSq_eq_norm_sq,wave_unit,one_pow]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← wave_re]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,zero_add]
  linear_combination b^2 * hw

private theorem chord {δ : ℝ} {s : Angle} (h : s ∈ regularPhase δ) :
    4*δ ≤ ‖wave s - 1‖ := by
  let t := turnRep s
  have hs : (t:Angle) = s := AddCircle.coe_equivIoc
  have he : 2*δ ≤ Real.sin (Real.pi*t) := by
    have H (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) : 2*x ≤ Real.sin (Real.pi*x) := by
      simpa only [show Real.pi / 2 * (2*x) = Real.pi*x by ring] using
        Real.le_sin_mul (show 0 ≤ 2*x by positivity) (show 2*x ≤ 1 by linarith)
    have ht : t ∈ Ioc (0:ℝ) (0+1) := (AddCircle.equivIoc (1:ℝ) 0 s).2
    change t ∈ regularTurns δ at h
    rcases le_total t (1/2) with e|e
    · have hδ : δ ≤ t := by rcases h with h|h <;> linarith [h.1]
      exact (by linarith : 2*δ ≤ 2*t).trans (H t ht.1.le e)
    · have hδ : δ ≤ 1-t := by rcases h with h|h <;> linarith [h.2]
      have h' := H (1-t) (by linarith [ht.2]) (by linarith)
      rw [show Real.pi*(1-t) = Real.pi - Real.pi*t by ring, Real.sin_pi_sub] at h'
      linarith
  have eq : ‖wave s-1‖^2 = (2*Real.sin (Real.pi*t))^2 := by
    have e := norm_pair (-1) 1 s
    simp only [Complex.ofReal_neg,Complex.ofReal_one,one_mul,neg_add_eq_sub] at e
    rw [e,← hs,harmonicCos_coe, mul_assoc (2:ℝ) Real.pi t,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t)]
  nlinarith [norm_nonneg (wave s-1)]

private theorem rotation (D d : ℂ) {r : ℝ} (hr : 0 < r) :
    circleUniform {x | ‖D+wave x*d‖ ≤ r} ≤ ENNReal.ofReal (16*r/(‖D‖+r)) := by
  let A := {x | ‖D+wave x*d‖ ≤ r}
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := h
    change ‖D+wave x*d‖ ≤ r at hx
    have hpos : 0 < ‖D‖+r := by positivity
    by_cases small : ‖D‖ ≤ 2*r
    · exact prob_le_one.trans (ENNReal.one_le_ofReal.mpr
        ((one_le_div hpos).mpr (by linarith)))
    have hd : ‖D‖+r ≤ 3*‖d‖ := by
      have hh := norm_sub_le (D+wave x*d) (wave x*d)
      rw [add_sub_cancel_right,norm_mul,wave_unit] at hh
      linarith
    let δ := 4*r/(‖D‖+r)
    have hδ : 0 < δ := by unfold δ;positivity
    have sub : A ⊆ (fun t => -x+t) ⁻¹' (regularPhase δ)ᶜ := by
      intro y hy he
      change ‖D+wave y*d‖ ≤ r at hy
      have hp := chord (show -x+y ∈ regularPhase δ from he)
      have hh := norm_sub_le (D+wave y*d) (D+wave x*d)
      rw [add_sub_add_left_eq_sub,← sub_mul,norm_mul] at hh
      have eq : ‖wave y-wave x‖ = ‖wave (-x+y)-1‖ := by
        have h := norm_mul (wave x) (wave (-x+y)-1)
        rwa [wave_unit,one_mul,mul_sub,mul_one,← wave_add, add_neg_cancel_left] at h
      rw [eq] at hh
      have eql : δ*(‖D‖+r) = 4*r := div_mul_cancel₀ _ hpos.ne'
      nlinarith [mul_le_mul_of_nonneg_right hp (norm_nonneg d),
        mul_le_mul_of_nonneg_left hd hδ.le]
    refine (measure_mono sub).trans ?_
    rw [measure_preimage_add]
    exact (harmonic_bad_mass δ hδ.le).trans_eq (by unfold δ;congr 1;ring)
  · change circleUniform A ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le


theorem pair_concentration (D : ℂ) {a b A δ r : ℝ} (hA : 0 < A)
    (ha : A ≤ |a|) (hb : A ≤ |b|) (hδ : 0 < δ) (hr : 0 < r) :
    (circleUniform.prod circleUniform) {p : Angle × Angle |
      p.1 ∈ regularPhase δ ∧ ‖D+wave p.2*((a:ℂ)+b*wave p.1)‖ ≤ r} ≤
      ENNReal.ofReal (4*r^2/(A^2*δ)) := by
  let d (s : Angle) := (a:ℂ)+b*wave s
  let S := {p : Angle × Angle | p.1 ∈ regularPhase δ ∧ ‖D+wave p.2*d p.1‖ ≤ r}
  have hw := continuous_wave.measurable
  have hd : Measurable d := measurable_const.add (measurable_const.mul hw)
  have mS : MeasurableSet S := (measurable_fst (measurableSet_regularPhase δ)).inter
    (measurableSet_le (measurable_const.add ((hw.comp measurable_snd).mul
      (hd.comp measurable_fst))).norm measurable_const)
  let y := (‖D‖^2-a^2-b^2)/(2*a*b)
  let R := r*(‖D‖+r)/A^2
  have hR : 0 < R := by unfold R;positivity
  let T := {s : Angle | s ∈ regularPhase δ ∧ |harmonicCos s - y| ≤ R}
  have mT : MeasurableSet T := (measurableSet_regularPhase _).inter
    (measurableSet_le (measurable_harmonicCos.sub measurable_const).abs measurable_const)
  have ht (s x : Angle) (hx : (s,x) ∈ S) : s ∈ T := by
    obtain ⟨hs,hx⟩ := hx
    refine ⟨hs,?_⟩
    change ‖D+wave x*d s‖ ≤ r at hx
    have H := abs_norm_sub_norm_le D (-(wave x*d s))
    rw [norm_neg,norm_mul,wave_unit,one_mul,sub_neg_eq_add] at H
    have e : 2*|a| * |b| * |harmonicCos s-y| = |‖d s‖^2-‖D‖^2| := by
      rw [show (2:ℝ) = |(2:ℝ)| by norm_num,← abs_mul,← abs_mul,← abs_mul]
      unfold d y
      rw [norm_pair]
      congr 1
      have ha' := abs_pos.mp (hA.trans_le ha)
      have hb' := abs_pos.mp (hA.trans_le hb)
      field_simp
      ring
    have bd : |‖d s‖^2-‖D‖^2| ≤ r*(2*(‖D‖+r)) := by
      rw [abs_sub_comm, sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖D‖+‖d s‖),mul_comm (‖D‖+‖d s‖)]
      exact mul_le_mul (H.trans hx) (by linarith [(abs_le.mp (H.trans hx)).1])
        (by positivity) hr.le
    apply (le_div_iff₀ (by positivity : 0 < A^2)).mpr
    have low : 2*A*A*|harmonicCos s-y| ≤ 2*|a| * |b| * |harmonicCos s-y| := by gcongr
    linarith
  change circleUniform.prod circleUniform S ≤ _
  rw [Measure.prod_apply mS]
  let M := ENNReal.ofReal (16*r/(‖D‖+r))
  have bound : (fun s => circleUniform (Prod.mk s ⁻¹' S)) ≤ T.indicator (fun _ => M) := by
    intro s
    by_cases h : s ∈ T
    · rw [indicator_of_mem h]
      exact (measure_mono (fun _ hx => hx.2)).trans (rotation D (d s) hr)
    · rw [indicator_of_notMem h]
      have e : Prod.mk s ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun x hx => h (ht s x hx)
      exact (congrArg circleUniform e).trans_le measure_empty.le
  refine (lintegral_mono bound).trans ?_
  rw [lintegral_indicator mT,setLIntegral_const]
  refine (mul_le_mul_right (harmonic_good_band hδ y R hR.le) M).trans_eq ?_
  unfold M R
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

end ComplexWeierstrass.Pair
