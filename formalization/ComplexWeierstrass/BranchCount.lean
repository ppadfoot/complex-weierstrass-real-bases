import ComplexWeierstrass.Range

/-! A continuous-time counting lemma. At each step we integrate overlapping
children instead of rounding the base or changing the time partition. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def wide (S : Set ℝ) (r : ℝ) := {y : ℝ | ∃ x ∈ S, dist y x < r/2}

private theorem average_children {S : Set ℝ} (hb : Bornology.IsBounded S)
    {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (bound : ∀ x ∈ S, (volume (ball x r ∩ S)).toReal ≤ M) :
    ENNReal.ofReal r * volume S ≤ ENNReal.ofReal M * volume (wide S r) := by
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := ⟨by
    unfold μ;rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  let f : ℝ → ℂ := fun _ => 0
  have hf : Continuous f := continuous_const
  have H := thicken μ (G := S) (J := wide S r) hf (R := r/2) (M := M)
    (half_pos hr) (fun x hx z hz => ⟨⟨x,hx,hz⟩,by simp [f]⟩) (by
      intro x hx
      rw [Measure.map_apply (show Continuous (track f) from continuous_id.prodMk hf).measurable measurableSet_ball,
        show 2*(r/2) = r by ring]
      have eq : track f ⁻¹' ball (track f x) r = ball x r := by
        ext y
        simp [track,f,mem_ball,Prod.dist_eq]
      rw [eq]
      unfold μ
      rw [Measure.restrict_apply measurableSet_ball]
      exact bound _ hx) 0
  have eq : f ⁻¹' ball 0 (r/2) = univ :=
    eq_univ_of_forall (fun _ => mem_ball.mpr (by simp [f,hr]))
  rw [Measure.map_apply hf.measurable measurableSet_ball,
    Measure.map_apply hf.measurable measurableSet_ball,eq,
    Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    show 2*(r/2) = r by ring] at H
  simpa only [μ,Measure.restrict_apply_self] using H

private theorem combine {S : Set ℝ} (hb : Bornology.IsBounded S)
    {r A : ℝ} (hr : 0 < r) (_hA : 0 < A)
    (bound : ∀ x ∈ S, volume (ball x r ∩ S) * volume (wide S r) ≤
      ENNReal.ofReal (A*r)) : volume S ≤ ENNReal.ofReal A := by
  by_cases hs : S.Nonempty
  · obtain ⟨x,hx⟩ := hs
    have pos : 0 < volume (wide S r) :=
      (measure_ball_pos volume x (half_pos hr)).trans_le
        (measure_mono (fun _ h => ⟨x,hx,h⟩))
    have fin : volume (wide S r) ≠ ∞ := by
      obtain ⟨R,hR⟩ := isBounded_iff_subset_ball x |>.mp hb
      have sub : wide S r ⊆ ball x (r/2+R) := by
        rintro y ⟨z,hz,hy⟩
        exact mem_ball.mpr ((dist_triangle _ z _).trans_lt (add_lt_add hy (mem_ball.mp (hR hz))))
      exact ((measure_mono sub).trans_lt measure_ball_lt_top).ne
    let B := ENNReal.ofReal (A*r) / volume (wide S r)
    have hB : B ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top pos.ne'
    have h := average_children hb hr (M := B.toReal) ENNReal.toReal_nonneg
      (fun z hz => ENNReal.toReal_mono hB ((ENNReal.le_div_iff_mul_le
        (Or.inl pos.ne') (Or.inl fin)).mpr (bound z hz)))
    rw [ENNReal.ofReal_toReal hB] at h
    unfold B at h
    rw [ENNReal.div_mul_cancel pos.ne' fin, mul_comm A,
      ENNReal.ofReal_mul hr.le] at h
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hr).ne'
      ENNReal.ofReal_ne_top).mp h
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- At every occupied parent one may use a different reference point.
The lower bound on the total score is needed only along retained paths. -/
theorem count (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) (cost : ℕ → ℝ → ℝ) (S : Set ℝ)
    (l n : ℕ) (T : ℝ) (a : ℝ) (win : S ⊆ ball a (R l))
    (step : ∀ i ∈ Finset.Ico l (l+n), ∀ A ⊆ S, ∀ t, A ⊆ ball t (R i) →
      ∀ x ∈ A, volume (wide A (R (i+1))) ≤ ENNReal.ofReal (R i * Real.exp (-cost i x)))
    (path : ∀ x ∈ S, T ≤ ∑ i ∈ Finset.Ico l (l+n), cost i x) :
    volume S ≤ ENNReal.ofReal (2*R l * Real.exp (-T)) := by
  induction n generalizing l S T a with
  | zero =>
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      have hT := path x hx
      simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty] at hT
      refine (measure_mono win).trans ?_
      rw [Real.volume_ball]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
        (by have := hR l; positivity) (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hT)))
    · simp [not_nonempty_iff_eq_empty.mp h]
  | succ n ih =>
    have hl := hR l
    have hl' := hR (l+1)
    refine combine (isBounded_ball.subset win) hl' (by positivity) ?_
    intro x hx
    have h := step l (Finset.mem_Ico.mpr (by omega)) S Subset.rfl a win x hx
    let D := volume (wide S (R (l+1)))
    have hd : D ≠ ∞ := (h.trans_lt ENNReal.ofReal_lt_top).ne
    have hp : 0 < D := (measure_ball_pos volume x (half_pos hl')).trans_le
      (measure_mono (fun _ hx' => ⟨x,hx,hx'⟩))
    let c := -Real.log (D.toReal / R l)
    have hpos := ENNReal.toReal_pos hp.ne' hd
    have he : R l * Real.exp (-c) = D.toReal := by
      unfold c
      rw [neg_neg,Real.exp_log (div_pos hpos hl),mul_div_cancel₀ _ hl.ne']
    have bound (y : ℝ) (hy : y ∈ S) : cost l y ≤ c := by
      have hh := step l (Finset.mem_Ico.mpr (by omega)) S Subset.rfl a win y hy
      have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
      rw [ENNReal.toReal_ofReal (by positivity)] at h'
      apply neg_le_neg_iff.mp
      apply Real.exp_le_exp.mp
      exact (mul_le_mul_iff_right₀ hl).mp (he.trans_le h')
    have hc := ih (ball x (R (l+1)) ∩ S) (l+1) (T-c) x inter_subset_left
      (fun i hi A hA => step i (Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hi;omega))
        A (hA.trans inter_subset_right)) (by
          intro y hy
          have hp := path y hy.2
          rw [show l+n.succ = l+1+n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at hp
          linarith [bound y hy.2])
    have hv : volume (wide S (R (l+1))) = ENNReal.ofReal (R l * Real.exp (-c)) := by
      rw [he,ENNReal.ofReal_toReal hd]
    rw [hv]
    refine (mul_le_mul' hc le_rfl).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_neg c]
    field_simp

end ComplexWeierstrass.Transfer
