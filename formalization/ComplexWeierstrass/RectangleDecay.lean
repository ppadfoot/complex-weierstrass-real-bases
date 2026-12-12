import ComplexWeierstrass.Decay
import ComplexWeierstrass.Rectangles

/-! Rectangle rates at arbitrary exponential scales, with fixed multiplicative
factors allowed. The rate is linear in the two logarithmic side lengths. -/
noncomputable section
namespace ComplexWeierstrass.Return
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Filter Transfer
open scoped ENNReal Topology

variable {u v : ℕ → ℝ} {a b c d l : ℝ}

theorem Decay.interpolate (h : Decay v d) (hd : 0 < d) (hc : 0 < c)
    (lo : ∀ k : ℝ, 0 < k → k < c → ∀ᶠ n : ℕ in atTop, u n ≤ v ⌊k*n⌋₊)
    (hi : ∀ k : ℝ, c < k → ∀ᶠ n : ℕ in atTop, v ⌊k*n⌋₊ ≤ u n) :
    Decay u (d*c) := by
  have he : c < c+1 := by linarith
  have hp := ((h.resample (hc.trans he)).pos.and (hi _ he)).mono fun _ hz => hz.1.trans_le hz.2
  refine ⟨hp,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro l hl
    obtain ⟨k,hk,hk'⟩ := exists_between (max_lt hc ((div_lt_iff₀ hd).mpr
      (show l < c*d by rwa [mul_comm])))
    obtain ⟨p,h'⟩ := max_lt_iff.mp hk
    have e : l < d*k := by rw [mul_comm];exact (div_lt_iff₀ hd).mp h'
    filter_upwards [hp,lo k p hk',(h.resample p).lim.eventually (lt_mem_nhds e)] with n hn h₁ h₂
    exact lt_of_lt_of_le h₂ (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hn h₁))
      (Nat.cast_nonneg n))
  · intro l hl
    obtain ⟨k,hk,hk'⟩ := exists_between ((lt_div_iff₀ hd).mpr
      (show c*d < l by rwa [mul_comm]))
    have p := hc.trans hk
    have e : d*k < l := by rw [mul_comm];exact (lt_div_iff₀ hd).mp hk'
    filter_upwards [(h.resample p).pos,hi k hk,(h.resample p).lim.eventually (gt_mem_nhds e)]
      with n hn h₁ h₂
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hn h₁))
      (Nat.cast_nonneg n)) h₂

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P]

theorem rectangle_decay (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (hu : Decay u a) (hv : Decay v d) (ha : 0 < a) (hd : a*(-Real.log l)/Real.log b < d) :
    ∀ᵐ V ∂P, ∀ᵐ x ∂volume,
      Decay (fun n => (rectangle b l V x (u n) (v n)).toReal)
        (a + exponent P b l * (d-a*(-Real.log l)/Real.log b)) := by
  have hA := Real.log_pos hb
  have hi := inv_pos.mpr (zero_lt_one.trans hb)
  have hl₀ := hi.trans hl
  have hB := neg_pos.mpr (Real.log_neg hl₀ hl')
  let c := a / Real.log b
  have hc : 0 < c := div_pos ha hA
  have he : c*(-Real.log l) = a*(-Real.log l)/Real.log b := by unfold c;ring
  have h' : c*(-Real.log l) < d := he.trans_lt hd
  have pd := (mul_pos hc hB).trans h'
  let e := d/c + Real.log l
  have pe : 0 < e := by
    have hx : -Real.log l < d/c := (lt_div_iff₀ hc).mpr (by rwa [mul_comm])
    unfold e;linarith
  let q := Real.exp (-e)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pe)
  have hqlog : -Real.log q = e := by simp [q]
  have ht := (height_test (d:=1) hb hl hl' erg inv).mp
    (.of_forall fun V => Fibres.bilateral_lower hb hl hl' V)
  have hu' := (Decay.geom hi).change (by simp : -Real.log b⁻¹ = Real.log b)
  have hv' := (Decay.geom (mul_pos hl₀ hq)).change
    (show -Real.log (l*q) = d/c by
      rw [Real.log_mul hl₀.ne' hq.ne'];unfold q e;rw [Real.log_exp];ring)
  have ca : Real.log b*c = a := by unfold c;field_simp
  have cd : d/c*c = d := div_mul_cancel₀ _ hc.ne'
  filter_upwards [rectangle_rate hb hl hl' hq hq' erg inv] with V hV
  filter_upwards [hV] with x hx
  let r (n : ℕ) := (rectangle b l V x (b⁻¹^n) ((l*q)^n)).toReal
  have H : Decay r (Real.log b+exponent P b l*e) :=
    ⟨.of_forall fun n => ENNReal.toReal_pos (rectangle_pos hb hl hl' hq V x n).ne'
      (rectangle_finite _ _ _ _ _ _),by rwa [← hqlog]⟩
  have hd' := add_pos hA (mul_pos (zero_lt_one.trans_le ht) pe)
  have E : (Real.log b + exponent P b l*e)*c =
      a + exponent P b l*(d-a*(-Real.log l)/Real.log b) := by
    rw [add_mul,ca,mul_assoc,← he]
    unfold e;rw [add_mul,cd];ring
  rw [← E]
  apply H.interpolate hd' hc
  · intro k pk hk
    have eu := hu.lt (hu'.resample pk) ((mul_lt_mul_of_pos_left hk hA).trans_eq ca)
    have ev := hv.lt (hv'.resample pk) ((mul_lt_mul_of_pos_left hk (div_pos pd hc)).trans_eq cd)
    filter_upwards [eu,ev] with n hu₁ hv₁
    exact ENNReal.toReal_mono (rectangle_finite _ _ _ _ _ _)
      (rectangle_mono _ _ _ _ hu₁.le hv₁.le)
  · intro k hk
    have pk := hc.trans hk
    have eu := (hu'.resample pk).lt hu (ca.symm.trans_lt (mul_lt_mul_of_pos_left hk hA))
    have ev := (hv'.resample pk).lt hv (cd.symm.trans_lt (mul_lt_mul_of_pos_left hk (div_pos pd hc)))
    filter_upwards [eu,ev] with n hu₁ hv₁
    exact ENNReal.toReal_mono (rectangle_finite _ _ _ _ _ _)
      (rectangle_mono _ _ _ _ hu₁.le hv₁.le)

end ComplexWeierstrass.Return
