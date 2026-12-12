import ComplexWeierstrass.ResponseCompare

/-! A one-scale obstruction in terms of actual translated images of short intervals. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

theorem columns_zero (b l : ℝ) (V : PhaseTorus) (c : ℂ) : columns b l V c 0 = 0 := by
  have hw : wave 0 = 1 := by simpa using wave_coe 0
  simp [columns,col,colTerm,term,splitC,Prod.ext_iff,hw]

theorem uniform_size (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : PhaseTorus) (n : ℕ) (p : Param), ‖p‖ ≤ 2 →
      ∀ x ∈ Icc (0:ℝ) 1,
      dist (planar b l (vary V c (l^n) p) x) (planar b l V x) ≤ l^n*D := by
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  obtain ⟨θ,K,pt,pk,hk⟩ := power_error hb hl hl' hs hs'
  obtain ⟨J,pj,hj⟩ := columns_scale hb pl hs hs'
  refine ⟨K+4*J,by positivity,fun V n p hp x hx => ?_⟩
  have pn := pow_pos pl n
  have H := hj V 0 x 0 (by rw [pow_zero,inv_one,dist_zero_right,Real.norm_of_nonneg hx.1];exact hx.2)
  rw [columns_zero,dist_zero_right,pow_zero,mul_one] at H
  have z := (move_bound (columns b l V c x) hp).trans
    (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 4))
  have a := (hk _ pn V x hx p hp).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right pk.le (Real.rpow_le_one pn.le
    (pow_le_one₀ pl.le hl'.le) pt.le)) pn.le)
  refine (dist_triangle _ (planar b l V x+l^n • move (columns b l V c x) p) _).trans ?_
  rw [dist_eq_norm (_ + _) (planar b l V x),add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pn.le,mul_add]
  exact add_le_add a (mul_le_mul_of_nonneg_left z pn.le)


def fav (b l : ℝ) (V : PhaseTorus) (c : ℂ) (n : ℕ) (ξ : Measure ℝ) (y : Plane) (d r m : ℝ) :=
  {p : Param | ‖p‖ ≤ 2 ∧ 1/2 ≤ ξ.real (localHits (planar b l V)
      (planar b l (vary V c (l^n) p)) y d (l^n*(r/8)) m)}

theorem obstruction (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (hs : b⁻¹ < l*‖c‖) (hs' : l*‖c‖ < 1) :
    ∃ C q D : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ 0 < D ∧
    ∀ (V : PhaseTorus) (n : ℕ) (r g B S L : ℝ), C*q^n ≤ r/4 →
      0 < r → 0 < g → 0 ≤ B → 0 ≤ S → 0 ≤ L →
      ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set (ℝ × ℝ)),
      MeasurableSet A → (∀ z ∈ A, z.2 ∈ Icc (0:ℝ) 1) →
      Caps μ ν A (valueAt b l V n) r B S →
      (∀ z, μ (columns b l V c ⁻¹' ball z g) ≤ ENNReal.ofReal L) →
      ∀ (y : Plane) (d m M : ℝ), 0 < m →
      (Fibres.length.map (planar b l V)).real
        (closedBall y (d+2*(l^n*D)+l^n*(r/8))) ≤ M →
      1/2 ≤ directions.real (fav b l V c n ((samples μ ν A).map (pointAt b n)) y d r m) →
      m ≤ 8*M*(B*L+(4*r/g)*S) := by
  obtain ⟨C,q,pc,pq,hq,H⟩ := comparison hb hl hl' hs hs'
  obtain ⟨D,pd,hD⟩ := uniform_size hb hl hl' hs hs'
  refine ⟨C,q,D,pc,pq,hq,pd,?_⟩
  intro V n r g B S L small pr pg pB pS pL μ ν _ _ A ma sub cap close y d m M pm coarse big
  have pl := (inv_pos.mpr (zero_lt_one.trans hb)).trans hl
  have pn := pow_pos pl n
  let ξ := samples μ ν A
  let η := ξ.map (pointAt b n)
  let κ := ξ.map (model (columns b l V c) (valueAt b l V n))
  let F (p : Param) := (κ.prod κ).real (similar r p)
  have pM := measureReal_nonneg.trans coarse
  have ae : ∀ᵐ z ∂ξ, z.2 ∈ Icc (0:ℝ) 1 := (ae_restrict_mem ma).mono sub
  have contain : fav b l V c n η y d r m ≤ᵐ[directions] {p | (1/2:ℝ)^2*m ≤ M*F p} := by
    filter_upwards [H V n r small] with p hp
    intro h
    have H₁ := local_pairs (μ:=η) (y:=y) (d:=d) (measurable_planar b l V)
      (measurable_planar b l (vary V c (l^n) p)) (by positivity : 0 < l^n*(r/8)) pm (hD V n p h.1)
    rw [show 4*(l^n*(r/8)) = l^n*(r/2) by ring] at H₁
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h.2 2) pm.le).trans
      (H₁.trans (mul_le_mul coarse (hp ξ ae) measureReal_nonneg pM))
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p =>
    mul_nonneg pM (show 0 ≤ F p from measureReal_nonneg))
    ((similar_integrable κ r).const_mul M) ((1/2:ℝ)^2*m)
  rw [integral_const_mul] at mark
  have h₁ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae contain)
  have h₂ := (mul_le_mul_of_nonneg_left (big.trans h₁)
    (by positivity : 0 ≤ (1/2:ℝ)^2*m)).trans mark
  have gain := sample_pairs ma (columns_meas ..) (valueAt_meas ..) pr pg pS pB cap close pL
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left gain pM)
  linarith

end ComplexWeierstrass.Response
