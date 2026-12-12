import ComplexWeierstrass.StripMeasures

/-! Averaging a translation along a line costs one small interval and one transverse strip. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Slicing
open scoped ENNReal NNReal Topology

variable {a e r g B S : ℝ} {μ : Measure Plane} [IsFiniteMeasure μ]

def StripCap (μ : Measure Plane) (r S : ℝ) : Prop :=
  ∀ a e : ℝ, a^2+e^2=1 → ∀ t, μ (strip a e t r) ≤ ENNReal.ofReal S

def BallCap (μ : Measure Plane) (r B : ℝ) : Prop :=
  ∀ y, μ (closedBall y r) ≤ ENNReal.ofReal B

theorem unit_normal {v : Plane} (hv : 0 < ‖v‖) :
    ∃ a e : ℝ, a^2+e^2=1 ∧ -e*v.1+a*v.2=0 := by
  let L := Real.sqrt (v.1^2+v.2^2)
  have h : 0 < v.1^2+v.2^2 := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,lt_max_iff] at hv
    rcases hv with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (abs_pos.mp h))
  have p : 0 < L := Real.sqrt_pos.mpr h
  have hh : L^2 = v.1^2+v.2^2 := Real.sq_sqrt h.le
  refine ⟨v.1/L,v.2/L,?_,?_⟩
  · rw [div_pow,div_pow,← add_div,← hh,div_self (by positivity)]
  · field_simp;ring

theorem project_small (h : a^2+e^2=1) {u v y : Plane} {s : ℝ}
    (ht : -e*v.1+a*v.2=0) (hd : ‖u-y+s • v‖ ≤ r) :
    u ∈ strip a e (frame a e y).2 (2*r) := by
  let z := u-y+s • v
  have hp := (norm_nonneg _).trans hd
  have ha : |a| ≤ 1 := by nlinarith [sq_abs a,sq_nonneg e]
  have he : |e| ≤ 1 := by nlinarith [sq_abs e,sq_nonneg a]
  have eq : (frame a e u).2-(frame a e y).2 = -e*z.1+a*z.2 := by
    simp only [z,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,frame]
    linear_combination -s * ht
  change |(frame a e u).2-(frame a e y).2| ≤ _
  rw [eq,two_mul]
  have hz : max |z.1| |z.2| ≤ r := hd
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_neg]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) he).trans (max_le_iff.mp hz).1)
    ((mul_le_of_le_one_left (abs_nonneg _) ha).trans (max_le_iff.mp hz).2)

theorem line_window (_hr : 0 < r) (hg : 0 < g) {v : Plane} (hv : g ≤ ‖v‖) (u : Plane) :
    unitLaw {x | ‖u+x • v‖ ≤ r} ≤ ENNReal.ofReal (4*r/g) := by
  rcases (Set.eq_empty_or_nonempty {x : ℝ | ‖u+x • v‖ ≤ r}) with he|⟨t,ht⟩
  · simp [he]
  have H : {x : ℝ | ‖u+x • v‖ ≤ r} ⊆ closedBall t (2*r/g) := by
    intro x hx
    rw [mem_closedBall,Real.dist_eq,le_div_iff₀ hg]
    refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
    have h := (norm_sub_le (u+x • v) (u+t • v)).trans (add_le_add hx ht)
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,← two_mul] at h
    exact h
  refine ((Measure.restrict_le_self (μ:=volume) _).trans (measure_mono H)).trans_eq ?_
  rw [Real.volume_closedBall]
  congr 1;ring

theorem strip_window (hr : 0 < r) (hg : 0 < g) {v : Plane} (hv : g ≤ ‖v‖)
    (cap : StripCap μ (2*r) S) (y : Plane) :
    (unitLaw.prod μ) {p | ‖p.2-y+p.1 • v‖ ≤ r} ≤ ENNReal.ofReal ((4*r/g)*S) := by
  obtain ⟨a,e,h,ht⟩ := unit_normal (hg.trans_le hv)
  let A := strip a e (frame a e y).2 (2*r)
  have ma := measurable_strip a e (frame a e y).2 (2*r)
  have me : MeasurableSet {p : ℝ × Plane | ‖p.2-y+p.1 • v‖ ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.prod_apply_symm me]
  refine le_trans (b:=∫⁻ u, A.indicator (fun _ => ENNReal.ofReal (4*r/g)) u ∂μ) ?_ ?_
  · refine lintegral_mono fun u => ?_
    by_cases hu : u ∈ A
    · rw [indicator_of_mem hu]
      exact line_window hr hg hv (u-y)
    · rw [indicator_of_notMem hu]
      exact le_of_eq (measure_mono_null (fun t h' =>
        (hu (project_small h ht (s:=t) h')).elim) measure_empty)
  · rw [lintegral_indicator ma,setLIntegral_const,ENNReal.ofReal_mul (by positivity : 0 ≤ 4*r/g)]
    exact mul_le_mul_right (cap _ _ h _) _

end ComplexWeierstrass.Response
