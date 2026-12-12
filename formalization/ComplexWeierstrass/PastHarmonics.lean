import ComplexWeierstrass.PastGroup

/-! Orthogonality on the compact group of perturbations with fixed future. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass MeasureTheory Set Pair
open scoped ENNReal Topology

instance (b : ℝ) : MeasurableSpace (group b) := borel _
instance (b : ℝ) : BorelSpace (group b) := ⟨rfl⟩

def law (b : ℝ) : Measure (group b) := Measure.addHaarMeasure ⊤

instance (b : ℝ) : IsProbabilityMeasure (law b) := by
  constructor
  simpa [law] using
    Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (group b)))

instance (b : ℝ) : Measure.IsAddLeftInvariant (law b) := by unfold law; infer_instance

variable {b : ℝ}

theorem int {f : group b → ℝ} (hf : Continuous f) : Integrable f (law b) :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem cos_cont : Continuous harmonicCos := by
  rw [← show (fun t => (wave t).re) = harmonicCos from funext wave_re]
  exact Complex.continuous_re.comp continuous_wave

theorem cos_bound (t : Angle) : ‖harmonicCos t‖ ≤ 1 := by
  rw [← wave_re,Real.norm_eq_abs,← wave_unit t]
  exact Complex.abs_re_le_norm _

theorem vanishes (ξ : group b →+ Angle) (hξ : Continuous ξ) (w : group b)
    (hw : ξ w ≠ 0) (t : Angle) :
    ∫ z, harmonicCos (t + ξ z) ∂law b = 0 := by
  let f (z : group b) := wave (t + ξ z)
  have hc : Continuous f := continuous_wave.comp (continuous_const.add hξ)
  have hf : Integrable f (law b) :=
    hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have shift (z : group b) : f (w+z) = wave (ξ w) * f z := by
    unfold f
    rw [map_add,add_left_comm,wave_add]
  have hi := integral_add_left_eq_self (μ:=law b) f w
  simp only [shift,integral_const_mul] at hi
  have hz : ∫ z, f z ∂law b = 0 := by
    by_contra hn
    apply hw
    apply AddCircle.injective_toCircle (one_ne_zero : (1:ℝ) ≠ 0)
    apply Circle.coe_injective
    simpa [wave] using (mul_eq_right₀ hn).mp hi
  simp only [← wave_re]
  exact (integral_re hf).trans (by rw [hz];rfl)

def χ (b : ℝ) (i : ℕ) : group b →+ Angle where
  toFun z := coord z i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem char_cont (i : ℕ) : Continuous (χ b i) :=
  (continuous_apply (Int.negSucc i)).comp continuous_subtype_val

def form (τ : ℕ → Angle) (i : ℕ) (z : group b) := harmonicCos (τ i + χ b i z)

theorem form_cont (τ : ℕ → Angle) (i : ℕ) : Continuous (form (b:=b) τ i) :=
  cos_cont.comp (continuous_const.add (char_cont i))

theorem zero_mean (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (τ : ℕ → Angle) (i : ℕ) : ∫ z, form τ i z ∂law b = 0 := by
  obtain ⟨w,hw,_⟩ := seed hb E hp
  apply vanishes (χ b i) (char_cont i) (delay hb i w) _ (τ i)
  simpa [χ] using (delay_same hb i w 0).trans_ne hw

theorem cos_pair (s t : Angle) :
    2 * (harmonicCos s * harmonicCos t) = harmonicCos (s+t)+harmonicCos (s-t) := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.coe_add,← AddCircle.coe_sub]
  simp only [harmonicCos_coe,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  ring

theorem pair_int (τ : ℕ → Angle) (i j : ℕ) :
    2 * (∫ z, form τ i z * form τ j z ∂law b) =
    (∫ z, harmonicCos ((τ i+τ j) + (χ b i + χ b j) z) ∂law b) +
    ∫ z, harmonicCos ((τ i-τ j) + (χ b i - χ b j) z) ∂law b := by
  rw [← integral_const_mul,← integral_add]
  · apply integral_congr_ae
    filter_upwards with z
    simp only [form,cos_pair,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
    congr 2 <;> abel
  · exact int (cos_cont.comp (continuous_const.add ((char_cont i).add (char_cont j))))
  · exact int (cos_cont.comp (continuous_const.add ((char_cont i).sub (char_cont j))))

theorem orthogonal (hb : b ≠ 0) (E : PrimitiveEquation b) (hp : 2 ≤ E.p)
    (τ : ℕ → Angle) {i j : ℕ} (h : i ≠ j) :
    ∫ z, form τ i z * form τ j z ∂law b = 0 := by
  obtain ⟨w,hw,_⟩ := seed hb E hp
  let v := delay hb (max i j) w
  have hv : (χ b i + χ b j) v ≠ 0 ∧ (χ b i - χ b j) v ≠ 0 := by
    change coord v i + coord v j ≠ 0 ∧ coord v i - coord v j ≠ 0
    rcases lt_or_gt_of_ne h with h|h
    · simp [v, max_eq_right h.le,delay_zero hb j w h,
        show coord (delay hb j w) j = coord w 0 from delay_same hb j w 0,hw]
    · simp [v, max_eq_left h.le,delay_zero hb i w h,
        show coord (delay hb i w) i = coord w 0 from delay_same hb i w 0,hw]
  have eq := pair_int (b:=b) τ i j
  rw [vanishes _ ((char_cont i).add (char_cont j)) v hv.1,
      vanishes _ ((char_cont i).sub (char_cont j)) v hv.2] at eq
  linarith

theorem half (τ : ℕ → Angle) {k : ℕ} {w : group b} (hw : coord w k + coord w k ≠ 0) :
    ∫ z, form τ k z * form τ k z ∂law b = 1/2 := by
  have eq := pair_int (b:=b) τ k k
  rw [vanishes (χ b k + χ b k) ((char_cont k).add (char_cont k)) w hw] at eq
  have hz : harmonicCos 0 = 1 := by simpa using harmonicCos_coe 0
  simp [hz] at eq
  linarith

end ComplexWeierstrass.Past
