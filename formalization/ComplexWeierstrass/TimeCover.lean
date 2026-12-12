import ComplexWeierstrass.RoundedTime

/-! The two inputs to the shear estimate follow from a time cover,
a single-scale bound for time intervals, and joint masses in small boxes. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof ProbabilityTheory MeasureTheory Filter Set Metric Transfer Shear
open scoped ENNReal Topology ProbabilityTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} {Y : ℝ → Plane}
    {L : Set ℝ} {w B R A r ε : ℝ}

theorem round_cover (hε : 0 < ε) (s : Finset ℝ) :
    ∃ a : ℝ → ℝ, Measurable a ∧ (∀ x, |x-a x| ≤ ε) ∧
      ∀ x, (∃ y ∈ s, dist x y ≤ ε) → a x ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,measurable_id,by simp [hε.le],by simp⟩
  | @insert z s hz ih =>
    obtain ⟨a,ma,ha,hs⟩ := ih
    let C := closedBall z ε
    let g := C.piecewise (fun _ => z) a
    refine ⟨g,Measurable.piecewise measurableSet_closedBall measurable_const ma,fun x => ?_,
      fun x hx => ?_⟩
    · by_cases h : x ∈ C
      · rw [show g x = z from piecewise_eq_of_mem _ _ _ h,← Real.dist_eq]
        exact h
      · rw [show g x = a x from piecewise_eq_of_notMem _ _ _ h]
        exact ha x
    · by_cases h : x ∈ C
      · rw [show g x = z from piecewise_eq_of_mem _ _ _ h]
        exact Finset.mem_insert_self _ _
      · rw [show g x = a x from piecewise_eq_of_notMem _ _ _ h]
        apply Finset.mem_insert_of_mem
        apply hs x
        obtain ⟨y,hy,hd⟩ := hx
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (h hd).elim
        · exact ⟨y,hy,hd⟩

theorem rounded_time_bound (ma : Measurable a) (err : ∀ x, |x-a x| ≤ ε)
    (mass : μ univ ≤ 1) (H : ∀ x, μ.real (closedBall x (r+ε)) ≤ A) (hA : 0 ≤ A) :
    ((μ.map a).prod (μ.map a)).real (close r) ≤ A := by
  let σ := μ.map a
  have H' (x : ℝ) : σ (Prod.mk x ⁻¹' close r) ≤ ENNReal.ofReal A := by
    have e : Prod.mk x ⁻¹' close r = ball x r := by
      ext y
      simp [close,Real.dist_eq,abs_sub_comm x y]
    rw [e,show σ = _ from rfl,Measure.map_apply ma measurableSet_ball]
    refine le_trans (measure_mono ?_) ((ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (H x)))
    intro y hy
    refine mem_closedBall.mpr ((dist_triangle _ (a y) _).trans ?_)
    have h₁ : dist (a y) x < r := hy
    rw [Real.dist_eq y]
    linarith [err y]
  have bd : (σ.prod σ) (close r) ≤ ENNReal.ofReal A := by
    rw [Measure.prod_apply (close_meas r)]
    refine (lintegral_mono H').trans ?_
    rw [lintegral_const]
    apply mul_le_of_le_one_right'
    simpa [σ,Measure.map_apply ma] using mass
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bd).trans_eq (ENNReal.toReal_ofReal hA)

theorem from_cover (hε : 0 < ε) (hw : 0 < w) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (mass : μ univ ≤ 1) (my : Measurable Y)
    (s : Finset ℝ) (size : (s.card:ℝ)*w ≤ 1/4)
    (support : ∀ᵐ x ∂μ, ∃ y ∈ s, dist x y ≤ ε)
    (time : ∀ x, μ.real (closedBall x (r+ε)) ≤ A)
    (fine : ∀ x z, μ.real (closedBall x ε ∩ (Y ⁻¹' box z R⁻¹)) ≤ w * B) :
    ∃ (D : Set ℝ) (a : ℝ → ℝ) (κ : Kernel ℝ Plane), MeasurableSet D ∧ μ.real Dᶜ ≤ 1/4 ∧
      Measurable a ∧ (∀ x, |x-a x| ≤ ε) ∧ IsFiniteKernel κ ∧
      (μ.restrict D).map (fun x => (a x,Y x)) = (μ.restrict D).map a ⊗ₘ κ ∧
      ((μ.restrict D).map a) univ ≤ 1 ∧
      (((μ.restrict D).map a).prod ((μ.restrict D).map a)).real (close r) ≤ A ∧
      ∀ u, bound (κ u) R B := by
  obtain ⟨a,ma,err,round⟩ := round_cover hε s
  have H (u : ℝ) (_ : u ∈ s) (z : Plane) :
      μ.real ((a ⁻¹' {u}) ∩ (Y ⁻¹' box z R⁻¹)) ≤ w * B := by
    refine (measureReal_mono (inter_subset_inter_left _ ?_)).trans (fine u z)
    intro x hx
    have e : a x = u := hx
    simpa only [mem_closedBall,Real.dist_eq,e] using err x
  obtain ⟨D,mD,loss,κ,_,he,hκ⟩ := rounded_kernel ma my (support.mono round) hw hB H
  have hm := (Measure.restrict_le_self (μ:=μ) (s:=D) univ).trans mass
  refine ⟨D,a,κ,mD,loss.trans size,ma,err,by assumption,he,?_,?_,hκ⟩
  · simpa [Measure.map_apply ma] using hm
  · exact rounded_time_bound ma err hm (fun x =>
      (ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)).trans (time x)) hA

end ComplexWeierstrass.Past
