import ComplexWeierstrass.NoiseParameters

/-! A Fourier moment on every translated square from conditional
nondegeneracy on compact-group cosets. -/
noncomputable section
namespace ComplexWeierstrass.Noise
open Weierstrass.StripProof MeasureTheory Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {n : ℕ} {r R q D c ρ : ℝ}

def fullSum (Z : X → Plane) (x : twins X n) :=
  total (fun _ => Z) x.1 + total (fun _ => Z) x.2

theorem spectrum_total (Z : X → Plane) (v : Plane) :
    spectrum (copies μ n) (total (fun _ => Z)) v = (spectrum μ Z v)^n := by
  unfold spectrum copies total
  simp_rw [char_sum]
  simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (ι:=Fin n) (μ:=μ)
    (fun z => character (dot (Z z) v))

theorem spectrum_full (Z : X → Plane) (v : Plane) :
    spectrum (pairLaw μ n) (fullSum Z) v = (spectrum μ Z v)^(n+n) := by
  let f (z : Fin n → X) := character (dot (total (fun _ => Z) z) v)
  have he (x : twins X n) : character (dot (fullSum Z x) v) = f x.1 * f x.2 := by
    unfold f
    rw [← character_add]
    congr 1
    simp [fullSum,dot,add_mul];ring
  unfold spectrum pairLaw
  simp_rw [he]
  rw [integral_prod_mul f f,pow_add]
  exact congrArg₂ (· * ·) (spectrum_total Z v) (spectrum_total Z v)

omit [MeasurableSpace X] in
theorem near {Z : X → Plane} {x : twins X n} (hn : 0 < n) (hr : 0 < r)
    {u : Plane} (h : fullSum Z x ∈ box u R) (hR : R ≤ r) :
    1/2 ≤ soft r (combined Z x - (Real.sqrt n)⁻¹ • u) := by
  have coord {a b : ℝ} (ha : a ∈ Icc (b-R) (b+R)) : (a-b)^2 ≤ r^2 := by
    have := abs_le.mpr (show -r ≤ a-b ∧ a-b ≤ r from
      ⟨by linarith [ha.1],by linarith [ha.2]⟩)
    simpa using pow_le_pow_left₀ (abs_nonneg _) this 2
  have bound : sq (fullSum Z x - u) ≤ r^2+r^2 :=
    add_le_add (coord (a:=(fullSum Z x).1) (b:=u.1) h.1)
      (coord (a:=(fullSum Z x).2) (b:=u.2) h.2)
  have eq : combined Z x = (Real.sqrt n)⁻¹ • fullSum Z x := (smul_add ..).symm
  rw [eq,← smul_sub,soft,le_div_iff₀ (lt_of_lt_of_le (by positivity) (le_max_left (r^2) _)),
    sq_smul,inv_pow,Real.sq_sqrt (by positivity)]
  have he : (n:ℝ)⁻¹ * sq (fullSum Z x - u) ≤ r^2+r^2 := by
    refine (mul_le_of_le_one_left (sq_nonneg' _) ?_).trans bound
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hh := max_le (le_add_of_nonneg_right (sq_nonneg r)) he
  linarith

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    [SecondCountableTopology X] {Z : X → Plane}

omit [BorelSpace X] [CompactSpace X] [MeasurableSpace X] [SecondCountableTopology X] in
theorem full_cont (h : Continuous Z) (n : ℕ) : Continuous (fullSum (n:=n) Z) := by
  have hh : Continuous (total (n:=n) (fun _ => Z)) :=
    continuous_finsetSum _ fun i _ => h.comp (continuous_apply i)
  exact (hh.comp continuous_fst).add (hh.comp continuous_snd)

theorem boxes (h : Continuous Z) (hn : 0 < n) (hr : 0 < r) (hR : R ≤ r) (u : Plane) :
    ((pairLaw μ n).map (fullSum Z)).real (box u R) ≤
      2 * mass μ n Z ((Real.sqrt n)⁻¹ • u) r := by
  let f (x : twins X n) := soft r (combined Z x - (Real.sqrt n)⁻¹ • u)
  have hc : Continuous f := (soft_cont hr).comp ((combined_cont h n).sub continuous_const)
  have hi := mul_meas_ge_le_integral_of_nonneg (μ:=pairLaw μ n) (f:=f)
    (ae_of_all _ fun _ => (soft_pos hr _).le) (integrate hc) (1/2)
  rw [Measure.real_def,Measure.map_apply (full_cont h n).measurable (measurable_box _ _)]
  have hh : fullSum Z ⁻¹' box u R ⊆ {x : twins X n | 1/2 ≤ f x} :=
    fun _ hx => near hn hr hx hR
  refine (measureReal_mono (μ:=pairLaw μ n) hh).trans ?_
  change _ ≤ 2 * ∫ x, f x ∂pairLaw μ n
  linarith

omit [CompactSpace X] in
theorem full_fourier (h : Continuous Z) (v : Plane) :
    ‖fourier ((pairLaw μ n).map (fullSum Z)) v‖^2 = ‖spectrum μ Z v‖^((n+n)*2) := by
  have hc : Continuous (fun p => character (dot p v)) :=
    continuous_character.comp (by unfold dot;fun_prop)
  rw [Weierstrass.StripProof.fourier,integral_map (full_cont h n).aemeasurable hc.aestronglyMeasurable]
  change ‖spectrum (pairLaw μ n) (fullSum Z) v‖^2 = _
  rw [spectrum_full,norm_pow,pow_mul]



/-- Arbitrarily slow power growth of one fixed Fourier moment on every
translated frequency square. The same moment works at all radii. -/
theorem moment [AddCommGroup X] [IsTopologicalAddGroup X] [Measure.IsAddLeftInvariant μ]
    (H : branching μ q D c Z) (hq : 0 < q) (hq' : q < 1) (hd : 0 ≤ D) (hc : 0 < c)
    (hρ : 0 < ρ) :
    ∃ p : ℕ, 2 ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ u : Plane,
      ∫ v in box u R, ‖spectrum μ Z v‖^p ≤ C * R^ρ := by
  obtain ⟨L,m,n,hL,hn,large,cover,small⟩ := parameters hq hq' D c hρ
  let r := q^L
  have hr : 0 < r := by unfold r;positivity
  have hr' : r < 1 := pow_lt_one₀ hq.le hq' hL.ne'
  refine ⟨(n+n)*2,by omega,4*Real.exp 2*Real.pi^2*r⁻¹^2,by positivity,?_⟩
  intro R hR u
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near_of_lt_one (inv_pos.mpr hR')
    (inv_le_one_of_one_le₀ hR) hr hr'
  let ν := (pairLaw μ n).map (fullSum Z)
  have bd (y : Plane) : ν.real (box y R⁻¹) ≤ 2*(factor D c m * r^2)^k :=
    (boxes H.1 hn (pow_pos hr k) hk' y).trans
      (mul_le_mul_of_nonneg_left (iterate H hn hc hd hq L large cover _ k) (by norm_num))
  have eq : ν.real univ = 1 := by
    simp [ν,Measure.real_def,Measure.map_apply (full_cont H.1 n).measurable]
  have est := fourier_square_energy ν hR' bd u
  rw [eq,mul_one] at est
  simp only [ν,full_fourier H.1] at est
  have hpow := power_estimate (factor_pos D hc m).le hr hR' hρ small hk hk'
  refine est.trans ?_
  convert mul_le_mul_of_nonneg_left hpow
    (by positivity : 0 ≤ 4*Real.exp 2*Real.pi^2) using 1 <;> ring

end ComplexWeierstrass.Noise
