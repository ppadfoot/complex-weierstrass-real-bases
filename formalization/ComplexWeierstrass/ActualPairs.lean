import ComplexWeierstrass.Perturbation

/-! Transfer from the linear model to close pairs for the actual perturbed
bilateral series, with an arbitrary measurable coarsening of time. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Set Pair Transfer Shear
open scoped ENNReal Topology

variable {b l R : ℝ} {a : ℝ → ℝ}

def lifted (b l : ℝ) (U : PhaseTorus) (n : ℕ) (a : ℝ → ℝ) (x : ℝ) : Shear.Point :=
  (a x, (((b*l)⁻¹^n)⁻¹) • planar b l (phaseShift^[n] U) x)

theorem measurable_lifted (b l : ℝ) (U : PhaseTorus) (n : ℕ) (ma : Measurable a) :
    Measurable (lifted b l U n a) :=
  ma.prodMk ((measurable_planar b l (phaseShift^[n] U)).const_smul (((b*l)⁻¹^n)⁻¹))

theorem approximation (W : Perturbation b l) (hb : 1 < b) (hl : b⁻¹ < l) (_hl' : l < 1)
    (U : PhaseTorus) (n : ℕ) (z : W.Ω) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (err : W.C * W.r^n ≤ R⁻¹/8)
    (round : |x-a x| * W.D ≤ R⁻¹/8) :
    let q := (b*l)⁻¹
    dist (planar b l (phaseShift^[n] (U+W.act z)) x)
      (q^n • project (W.Z U z) (lifted b l U n a x)) ≤ q^n * (R⁻¹/4) := by
  intro q
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hn := pow_pos hq n
  let Z := W.Z U z
  let Y := planar b l (phaseShift^[n] U) x
  have H : dist (planar b l (phaseShift^[n] (U+W.act z)) x)
      (Y + q^n • (x • Z)) ≤ q^n * (R⁻¹/8) := by
    rw [dist_eq_norm,← sub_sub]
    exact (W.approx U n z hx).trans (mul_le_mul_of_nonneg_left err hn.le)
  change dist _ (q^n • ((q^n)⁻¹ • Y + a x • Z)) ≤ _
  rw [smul_add,smul_inv_smul₀ hn.ne']
  refine (dist_triangle _ (Y+q^n • (x • Z)) _).trans ?_
  rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hn.le,dist_eq_norm (x • Z),← sub_smul,
    norm_smul,Real.norm_eq_abs]
  have hh := (mul_le_mul_of_nonneg_left (W.bound U z)
    (abs_nonneg (x-a x))).trans round
  exact (add_le_add H (mul_le_mul_of_nonneg_left hh hn.le)).trans_eq (by ring)

def nearPairs (f : ℝ → Plane) (r : ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 ∧ dist (f p.1) (f p.2) ≤ r}

theorem match_test (W : Perturbation b l) (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hR : 0 < R)
    (U : PhaseTorus) (n : ℕ) (z : W.Ω)
    (err : W.C * W.r^n ≤ R⁻¹/8)
    (round : ∀ x ∈ Icc (0:ℝ) 1, |x-a x| * W.D ≤ R⁻¹/8)
    {p : ℝ × ℝ} (hp : p ∈ nearPairs (planar b l (phaseShift^[n] (U+W.act z)))
      ((b*l)⁻¹^n * (R⁻¹/2))) :
    Real.exp (-1) ≤ test R (W.Z U z)
      (Prod.map (lifted b l U n a) (lifted b l U n a) p) := by
  obtain ⟨hx,hy,h⟩ := hp
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hn := pow_pos (inv_pos.mpr (zero_lt_one.trans h₀)) n
  have h₁ := approximation W hb hl hl' U n z hx err (round _ hx)
  have h₂ := approximation W hb hl hl' U n z hy err (round _ hy)
  have H := (dist_triangle4_left _ _ _ _).trans (add_le_add h (add_le_add h₁ h₂))
  rw [dist_smul₀,Real.norm_of_nonneg hn.le] at H
  apply test_lower hR
  apply (mul_le_mul_iff_right₀ hn).mp
  exact H.trans_eq (by ring)

theorem match_bound (W : Perturbation b l) (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1) (hR : 0 < R)
    (U : PhaseTorus) (n : ℕ) (z : W.Ω) (ma : Measurable a)
    (err : W.C * W.r^n ≤ R⁻¹/8)
    (round : ∀ x ∈ Icc (0:ℝ) 1, |x-a x| * W.D ≤ R⁻¹/8)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (μ.prod μ).real (nearPairs (planar b l (phaseShift^[n] (U+W.act z))) ((b*l)⁻¹^n * (R⁻¹/2))) ≤
      Real.exp 1 * collisions (μ.map (lifted b l U n a)) R (W.Z U z) := by
  let F := lifted b l U n a
  let Z := W.Z U z
  let A := {p | Real.exp (-1) ≤ test R Z p}
  have m := measurable_lifted b l U n ma
  have k : Measurable (test R Z) := (test_cont R).measurable.of_uncurry_left
  have H : (μ.prod μ).real (nearPairs (planar b l (phaseShift^[n] (U+W.act z))) ((b*l)⁻¹^n * (R⁻¹/2))) ≤
      ((μ.map F).prod (μ.map F)).real A := by
    rw [Measure.map_prod_map μ μ m m,Measure.real_def,Measure.real_def,Measure.map_apply
      (m.prodMap m) (measurableSet_le measurable_const k)]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ h => match_test W hb hl hl' hR U n z err round h)
  let ν := (μ.map F).prod (μ.map F)
  have hi : Integrable (test R Z) ν := integrable_test R measurable_const measurable_id
  have hh := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p =>
    (test_pos R Z p).le) hi (Real.exp (-1))
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact H.trans (by simpa only [Real.exp_neg,A,collisions] using hh)

end ComplexWeierstrass.Past
