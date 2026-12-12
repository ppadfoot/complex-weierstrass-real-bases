import ComplexWeierstrass.TimeCover

/-! A purely geometric criterion at one scale. There are no conditional
kernels, limits of measures, or entropy hypotheses in this statement. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear
open scoped ENNReal Topology ProbabilityTheory

variable {b l t h : ℝ}

theorem cover_gain (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (E : PrimitiveEquation b) (hp : 2 ≤ E.p) (ht : 0 < t) (ht' : t < 2) (hh : 0 < h) :
    ∃ δ τ s : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ τ ∧ τ < t ∧ t < s ∧
    ∀ᶠ R : ℝ in atTop, ∀ (U : PhaseTorus) (n : ℕ),
      let q := (b*l)⁻¹
      let F := planar b l (phaseShift^[n] U)
      let r := q^n * (R⁻¹/8)
      curvature q * b⁻¹^n ≤ R⁻¹/8 →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (ε w : ℝ), 0 < ε → 0 < w →
      ε * speed q ≤ R⁻¹/8 →
    ∀ (S : Finset ℝ), (S.card:ℝ)*w ≤ 1/4 →
      (∀ᵐ x ∂μ, ∃ y ∈ S, dist x y ≤ ε) →
      (∀ x, μ.real (closedBall x (R^(-δ)+ε)) ≤ (R^(-δ))^h) →
      (∀ x z, μ.real (closedBall x ε ∩ ((fun u => (q^n)⁻¹ • F u) ⁻¹' box z R⁻¹)) ≤
        w * R^(-τ)) →
    ∀ (y : Plane) (d m M : ℝ), 0 < m →
      (Fibres.length.map F).real (closedBall y (d+2*(q^n * (speed q+1))+r)) ≤ M →
      1/2 ≤ (law b).real (favoured b l U n μ y d r m (3/4)) →
      m ≤ M * R^(-s) := by
  obtain ⟨δ,τ,s,hδ,hδ',hτ,hτ',hs,H⟩ :=
    mass_gain hb hl hl' E hp ht ht' hh zero_lt_one zero_lt_one
  refine ⟨δ,τ,s,hδ,hδ',hτ,hτ',hs,?_⟩
  filter_upwards [H,eventually_gt_atTop (0:ℝ)] with R hR hR'
  intro U n q F r err μ _ ε w hε hw size S card cover time boxes y d m M hm coarse many
  have h₀ := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hq : 0 < q := inv_pos.mpr (zero_lt_one.trans h₀)
  have hq' : 0 < 1-q := sub_pos.mpr (inv_lt_one_of_one_lt₀ h₀)
  have p : 0 ≤ speed q := by unfold speed;positivity
  let Y := fun u => (q^n)⁻¹ • F u
  have my : Measurable Y := (measurable_planar b l (phaseShift^[n] U)).const_smul ((q^n)⁻¹)
  obtain ⟨D,a,κ,md,loss,ma,round,hκ,he,mass,tc,bx⟩ := from_cover
    hε hw (by positivity : 0 ≤ R^(-τ)) (by positivity : 0 ≤ (R^(-δ))^h)
    (measure_univ (μ:=μ)).le my S card cover time boxes
  refine hR U n err a ma (fun x _ => (mul_le_mul_of_nonneg_right (round x) p).trans size)
    (μ.restrict D) ((μ.restrict D).map a) κ he mass (by simpa only [one_mul] using tc)
    (by simpa only [one_mul] using bx) y d m M hm coarse ?_
  refine many.trans (measureReal_mono ?_)
  intro z hz
  let G := localHits F (planar b l (phaseShift^[n] (U+z.val))) y d r m
  change 3/4 ≤ μ.real G at hz
  change 1/2 ≤ (μ.restrict D).real G
  linarith [trimmed_mass (G:=G) (μ:=μ) md]

/-- A lower mass estimate in each active time interval gives the cover
needed in the criterion. The packing measure may include an enlarged
height neighbourhood and need not agree with the law being covered. -/
theorem time_cover {μ ν : Measure ℝ} [IsFiniteMeasure ν] {ε w a : ℝ}
    (hε : 0 < ε) (hw : 0 < w) (ha : 0 < a) (cost : ν.real univ * w ≤ a/4)
    (H : ∀ᵐ x ∂μ, a ≤ ν.real (closedBall x (ε/2))) :
    ∃ S : Finset ℝ, (S.card:ℝ)*w ≤ 1/4 ∧ ∀ᵐ x ∂μ, ∃ y ∈ S, dist x y ≤ ε := by
  let T := {x : ℝ | a ≤ ν.real (closedBall x (ε/2))}
  obtain ⟨S,hs,h⟩ := large_ball_cover (T:=T) (ν:=ν) (S:=univ) (half_pos hε) ha
    (fun _ hx => ⟨hx,subset_univ _⟩)
  refine ⟨S,?_,H.mono fun x hx => by simpa only [show 2*(ε/2)=ε by ring] using hs x hx⟩
  apply (mul_le_mul_iff_left₀ ha).mp
  rw [mul_right_comm]
  exact ((mul_le_mul_of_nonneg_right h hw.le).trans cost).trans_eq (by ring)

end ComplexWeierstrass.Past
