import ComplexWeierstrass.DimensionTests

/-! A dimension drop would force a ratio of two masses to decay faster
than its exact exponent. The time and height tests use a single scale. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Return
open scoped ENNReal Topology ProbabilityTheory

variable {b l t δ A D K e s τ h q : ℝ} {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem mesh_control {d : ℝ} (hp : 0 < d) {R : ℝ} (hR : 0 < R) :
    0 < mesh d R ∧ mesh d R ≤ R⁻¹ ∧ mesh d R * d ≤ R⁻¹/8 := by
  have hu := inv_pos.mpr hR
  unfold mesh
  refine ⟨by positivity,div_le_self hu.le (by linarith),?_⟩
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem tolerance (pA : 0 < A) (pδ : 0 < δ)
    (ph : A*h < D) (ht : τ < t) (hs : t < s) :
    ∃ e : ℝ, 0 < e ∧ 3*e < δ*D-A*δ*h ∧ 6*e < A*t-A*τ ∧ 2*e < A*s-A*t := by
  have h₁ := mul_lt_mul_of_pos_left ph pδ
  have h₂ := mul_lt_mul_of_pos_left ht pA
  have h₃ := mul_lt_mul_of_pos_left hs pA
  have hu : 0 < min ((δ*D-A*δ*h)/3) (min ((A*t-A*τ)/6) ((A*s-A*t)/2)) := by
    refine lt_min (by linarith) (lt_min (by linarith) (by linarith))
  obtain ⟨e,he,h⟩ := exists_between hu
  simp only [lt_min_iff] at h
  exact ⟨e,he,by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩

theorem no_drop (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (W : Perturbation b l)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ht : t = exponent P b l) (ht' : t < 2)
    (hD : 0 < Real.log b - t*(-Real.log l)) : False := by
  let A := Real.log b
  let D := A - t*(-Real.log l)
  have pA : 0 < A := Real.log_pos hb
  have pD : 0 < D := hD
  have pt : 0 < t := by
    rw [ht]
    exact zero_lt_one.trans_le ((height_test hb hl hl' erg inv).mp
      (.of_forall fun V => Fibres.bilateral_lower hb hl hl' V))
  let h := D/(2*A)
  have ph : 0 < h := by unfold h;positivity
  have sh : A*h < D := by
    unfold h;rw [← mul_div_assoc,div_lt_iff₀ (by positivity)];nlinarith
  obtain ⟨δ,τ,s,hδ,hδ',_,hτ,hs,H⟩ := finite_obstruction hb hl hl' W pt ht' ph
  obtain ⟨e,he,e₁,e₂,e₃⟩ := tolerance pA hδ sh hτ hs
  have hb₀ := zero_lt_one.trans hb
  have h₀ := (inv_lt_iff_one_lt_mul₀' hb₀).mp hl
  let q := (b*l)⁻¹
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ h₀
  have pQ := neg_pos.mpr (Real.log_neg hq hq')
  have pr := neg_pos.mpr (Real.log_neg W.rp W.rs)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (A/(-Real.log W.r)) ((-Real.log l)/(-Real.log q)))
  obtain ⟨hk₁,hk₂⟩ := max_lt_iff.mp hk
  let K := -Real.log (q^k)
  let Z := K*t
  have hk' : -Real.log l < K := by
    unfold K;rw [Real.log_pow,← mul_neg]
    exact (div_lt_iff₀ pQ).mp hk₂
  have good := dimension_tests W hb hl hl' erg inv ht (A:=A) rfl (D:=D) rfl hδ hδ' he k rfl hk'
  have dR : Decay (fun n : ℕ => b^n) (-A) := Decay.geom hb₀
  have dE : Decay (fun n : ℕ => W.C * W.r^(k*n)) (k*(-Real.log W.r)) := by
    simp_rw [pow_mul]
    exact ((Decay.geom (pow_pos W.rp k)).scale W.cp).change
      (by rw [Real.log_pow];ring)
  have err := dE.lt (dR.inv.div_const (by norm_num : (0:ℝ) < 8))
    (by rw [neg_neg];exact (div_lt_iff₀ pr).mp hk₁)
  let C := target (-Z-2*e)
  let w := target (D+3*e)
  let L := target (Z+e)
  let M := target (Z-e)
  let a := target (Z+D+e)
  let B := target (Z+δ*D-e)
  let J := target (Z+D+A*t-e)
  let m := target (Z+A*t+e)
  have size := (Decay.constant (by norm_num : (0:ℝ) < 2)).lt
    ((Decay.goal (-Z-2*e)).multiply (Decay.goal (Z+e))) (by linarith)
  have cost := ((Decay.goal (Z-e)).multiply (Decay.goal (D+3*e))).lt
    ((Decay.goal (Z+D+e)).div_const (by norm_num : (0:ℝ) < 4)) (by linarith)
  have time := ((Decay.goal (-Z-2*e)).multiply (Decay.goal (Z+δ*D-e))).lt
    ((dR.power (-δ)).power h) (by linarith)
  have fine := ((Decay.goal (-Z-2*e)).multiply (Decay.goal (Z+D+A*t-e))).lt
    ((Decay.goal (D+3*e)).multiply (dR.power (-τ))) (by linarith)
  have gap := ((Decay.goal (Z-e)).multiply (dR.power (-s))).lt (Decay.goal (Z+A*t+e)) (by linarith)
  have lim := (tendsto_pow_atTop_atTop_of_one_lt hb).eventually H
  have contra : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [good,err,size,cost,time,fine,gap,lim] with N g er sz co ti fi ga hN
    obtain ⟨U,G,mg,sub,big,hg⟩ := select_checks W erg inv g
    obtain ⟨hε,hε',rnd⟩ := mesh_control W.pos (pow_pos hb₀ N)
    have pos (x : ℝ) : 0 < target x N := pow_pos (Real.exp_pos _) N
    exact ga.not_ge (hN U (k*N) er.le _ (L N) (M N) (a N) (B N) (J N) (m N) (w N)
      (C N) hε hε' rnd (pos _) (pos _) (pos _) (pos _) (pos _).le (pos _).le (pos _)
      sz.le co.le ti.le fi.le G mg sub big hg)
  exact contra.exists.choose_spec

theorem exponent_of_perturbation {α : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (W : Perturbation b (b^(-α)))
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    exponent P b (b^(-α)) = min 2 (1/α) := by
  have hu := (exponent_bounds hb ha ha1 erg inv).2
  refine hu.eq_or_lt.resolve_right fun h => ?_
  obtain ⟨ht,hd⟩ := lt_min_iff.mp h
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  refine no_drop hb hl hl' W erg inv rfl ht ?_
  rw [Real.log_rpow (zero_lt_one.trans hb),neg_mul,neg_neg,← mul_assoc]
  exact sub_pos.mpr (mul_lt_of_lt_one_left (Real.log_pos hb) ((lt_div_iff₀ ha).mp hd))

theorem nonunit_exponent {α : ℝ} (hb : 1 < b) (ha : 0 < α) (ha1 : α < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P) :
    exponent P b (b^(-α)) = min 2 (1/α) := by
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha1
  obtain ⟨W⟩ := past_perturbation hb hl hl' E hp
  exact exponent_of_perturbation hb ha ha1 W erg inv

end ComplexWeierstrass.Past
