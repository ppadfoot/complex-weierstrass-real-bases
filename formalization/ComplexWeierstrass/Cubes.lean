import Weierstrass.Graph

/-! The two-height analogue of Weierstrass.UpperBound, using the product metric. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace ComplexWeierstrass

def square (u v r : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc u (u+r) ∧ z.im ∈ Icc v (v+r)}

theorem square_ediam (u v r : ℝ) : ediam (square u v r) ≤ ENNReal.ofReal (2*r) := by
  apply Metric.ediam_le
  intro x hx y hy
  rcases hx with ⟨⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩
  rcases hy with ⟨⟨h₅,h₆⟩, ⟨h₇,h₈⟩⟩
  rw [edist_dist, dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re, Complex.sub_im]
  have H : |x.re-y.re| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  have V : |x.im-y.im| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

theorem gridCell {x a w r : ℝ} (hr : 0 < r) (hx : x ∈ Icc a (a+w)) :
    ∃ i : Fin (⌊w/r⌋₊ + 1), x ∈ Icc (a + (i:ℕ)*r) (a + (i:ℕ)*r + r) := by
  have hdiff : 0 ≤ (x-a)/r := div_nonneg (sub_nonneg.mpr hx.1) hr.le
  have hle : (x-a)/r ≤ w/r := by gcongr; linarith [hx.2]
  let i : Fin (⌊w/r⌋₊ + 1) := ⟨⌊(x-a)/r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono hle)⟩
  have hbot := (le_div_iff₀ hr).mp (Nat.floor_le hdiff)
  have htop := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((x-a)/r))
  refine ⟨i, ?_, ?_⟩ <;> dsimp [i] <;> linarith

private def cube (u v w r : ℝ) : Set (ℝ × ℂ) := Icc u (u+r) ×ˢ square v w r

private theorem cube_ediam (u v w r : ℝ) (hr : 0 < r) :
    ediam (cube u v w r) ≤ ENNReal.ofReal (2*r) := by
  apply Metric.ediam_le
  intro x hx y hy
  rw [Prod.edist_eq]
  apply max_le _ ((Metric.edist_le_ediam_of_mem hx.2 hy.2).trans (square_ediam _ _ _))
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  apply abs_le.mpr
  constructor <;> linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2]

/-- Cover a bounded part of a complex-valued graph by cubes with explicit cardinality. -/
theorem holder_cube_cover (f : ℝ → ℂ) {C a r : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (u w : ℝ) (hw : 0 ≤ w)
    (holder : ∀ x ∈ Icc u (u+w), ∀ y ∈ Icc u (u+w), |x-y| ≤ 1 → ‖f x-f y‖ ≤ C * |x-y| ^ a) :
    ∃ P Q : ℕ, ∃ cover : Fin P × Fin Q × Fin Q → Set (ℝ × ℂ),
      (∀ i, ediam (cover i) ≤ ENNReal.ofReal (2*r)) ∧
      ((fun x : ℝ => (x,f x)) '' Icc u (u+w) ⊆ ⋃ i, cover i) ∧
      (P:ℝ)*(Q*Q) ≤ ((w+1)*(2*C+1)^2) * r ^ (2*a-3) := by
  let H := C*r^a
  have hH : 0 ≤ H := mul_nonneg hC (Real.rpow_nonneg hr.le _)
  let P := ⌊w/r⌋₊+1
  let Q := ⌊(2*H)/r⌋₊+1
  let left (i : Fin P) : ℝ := u + (i:ℕ)*r
  let bottom (i : Fin P) (j : Fin Q) : ℝ := (f (left i)).re - H + (j:ℕ)*r
  let back (i : Fin P) (j : Fin Q) : ℝ := (f (left i)).im - H + (j:ℕ)*r
  let cover (ijk : Fin P × Fin Q × Fin Q) :=
    cube (left ijk.1) (bottom ijk.1 ijk.2.1) (back ijk.1 ijk.2.2) r
  refine ⟨P, Q, cover, fun _ => cube_ediam _ _ _ _ hr, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hix⟩ := gridCell hr hx
    change x ∈ Icc (left i) (left i+r) at hix
    have habs : |x-left i| ≤ r := abs_le.mpr ⟨by linarith [hix.1], by linarith [hix.2]⟩
    have hy : left i ∈ Icc u (u+w) :=
      ⟨le_add_of_nonneg_right (by positivity),hix.1.trans hx.2⟩
    have height : ‖f x-f (left i)‖ ≤ H := (holder x hx _ hy (habs.trans hr1)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs ha) hC)
    have bin {y z : ℝ} (h : |y-z| ≤ H) : y ∈ Icc (z-H) ((z-H)+2*H) := by
      obtain ⟨a,b⟩ := abs_le.mp h
      constructor <;> linarith
    obtain ⟨j,hj⟩ := gridCell hr (bin ((Complex.abs_re_le_norm _).trans height))
    obtain ⟨k,hk⟩ := gridCell hr (bin ((Complex.abs_im_le_norm _).trans height))
    exact mem_iUnion.mpr ⟨(i,j,k), hix, hj, hk⟩
  · have horizontal : (P:ℝ) ≤ (w+1)/r := by
      dsimp [P]; push_cast
      have floorle := Nat.floor_le (by positivity : 0 ≤ w/r)
      have h : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
      calc
        _ ≤ w/r + 1/r := add_le_add floorle h
        _ = (w+1)/r := by ring
    have vertical : (Q:ℝ) ≤ (2*C+1)*(r^a/r) := by
      dsimp [Q]; push_cast
      have floorle := Nat.floor_le (by positivity : 0 ≤ 2*H/r)
      have h : 1 ≤ r^a/r := (le_div_iff₀ hr).mpr (by simpa using Real.self_le_rpow_of_le_one hr.le hr1 ha1)
      calc
        _ ≤ 2*H/r + 1 := by linarith
        _ ≤ 2*H/r + (r^a/r) := by linarith
        _ = _ := by dsimp [H]; ring
    calc
      _ ≤ ((w+1)/r)*(((2*C+1)*(r^a/r))*((2*C+1)*(r^a/r))) := by gcongr
      _ = _ := by
        rw [Real.rpow_sub hr, show 2*a=a+a by ring,Real.rpow_add hr,show r ^ (3:ℝ) = r^3 by norm_cast]
        ring

/-- Cover a unit of a complex-valued graph by cubes with explicit cardinality. -/
theorem holder_unit_cube_cover (f : ℝ → ℂ) {C a r : ℝ} (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (u : ℝ)
    (holder : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C * |x-y| ^ a) :
    ∃ P Q : ℕ, ∃ cover : Fin P × Fin Q × Fin Q → Set (ℝ × ℂ),
      (∀ i, ediam (cover i) ≤ ENNReal.ofReal (2*r)) ∧
      ((fun x : ℝ => (x,f x)) '' Icc u (u+1) ⊆ ⋃ i, cover i) ∧
      (P:ℝ)*(Q*Q) ≤ (2*(2*C+1)^2) * r ^ (2*a-3) := by
  simpa only [one_add_one_eq_two] using
    holder_cube_cover f hC ha ha1 hr hr1 u 1 zero_le_one (fun x _ y _ => holder x y)

/-- The critical Hausdorff measure is finite on each unit of the graph. -/
private theorem holder_unit_measure (f : ℝ → ℂ) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (u : ℝ) (holder : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C * |x-y| ^ a) :
    μH[3-2*a] ((fun x : ℝ => (x,f x)) '' Icc u (u+1)) < ∞ := by
  let r (n : ℕ) : ℝ := 1/(n+1:ℝ)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 := by dsimp [r]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  choose P Q cover hd hcov hcard using fun n =>
    holder_unit_cube_cover f hC ha ha1 (hr n) (hr1 n) u holder
  have zero : Tendsto (fun n => ENNReal.ofReal (2*r n)) atTop (𝓝 0) := by
    have H : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (H.const_mul 2)
  apply lt_of_le_of_lt (Measure.hausdorffMeasure_le_liminf_sum _ _ _ zero cover
    (.of_forall hd) (.of_forall hcov))
  apply lt_of_le_of_lt (b := ENNReal.ofReal ((2*(2*C+1)^2)*2^(3-2*a))) _ ENNReal.ofReal_lt_top
  apply liminf_le_of_frequently_le' (Frequently.of_forall ?_)
  intro n
  have hd0 : 0 ≤ 3-2*a := by linarith
  calc
    _ ≤ (Fintype.card (Fin (P n) × Fin (Q n) × Fin (Q n))) • (ENNReal.ofReal (2*r n))^(3-2*a) := by
      apply (Finset.sum_le_card_nsmul _ _ _ fun i _ => ENNReal.rpow_le_rpow (hd n i) hd0).trans_eq
      rw [Finset.card_univ]
    _ = ENNReal.ofReal (((P n:ℝ)*(Q n*Q n)) * ((2*r n)^(3-2*a))) := by
      simp only [nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2*r n) hd0,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (P n:ℝ)*(Q n*Q n)),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((2*(2*C+1)^2)*(r n)^(2*a-3)) * (2*r n)^(3-2*a) :=
          mul_le_mul_of_nonneg_right (hcard n) (Real.rpow_nonneg (by positivity) _)
        _ = _ := by
          rw [Real.mul_rpow (by norm_num) (hr n).le]
          have cancel : (r n)^(2*a-3) * (r n)^(3-2*a) = 1 := by
            rw [← Real.rpow_add (hr n), show 2*a-3+(3-2*a)=0 by ring, Real.rpow_zero]
          linear_combination (2*(2*C+1)^2)*2^(3-2*a)*cancel

/-- Sharp general upper dimension estimate for a graph with a local Hölder bound. -/
theorem dimH_complex_holder_graph_le (f : ℝ → ℂ) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (holder : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C * |x-y| ^ a) (I : Set ℝ) :
    dimH ((fun x : ℝ => (x,f x)) '' I) ≤ ENNReal.ofReal (3-2*a) := by
  let portion (k : ℤ) := (fun x : ℝ => (x,f x)) '' Icc (k:ℝ) (k+1)
  have cover : (fun x : ℝ => (x,f x)) '' I ⊆ ⋃ k, portion k := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_iUnion.mpr ⟨⌊x⌋, x, ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩, rfl⟩
  apply (dimH_mono cover).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro k
  have hpos : 0 ≤ 3-2*a := by linarith
  rw [ENNReal.ofReal_eq_coe_nnreal hpos]
  exact dimH_le_of_hausdorffMeasure_ne_top (holder_unit_measure f hC ha ha1 k holder).ne

end ComplexWeierstrass
