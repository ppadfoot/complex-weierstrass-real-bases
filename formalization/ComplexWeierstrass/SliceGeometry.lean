import ComplexWeierstrass.SliceCover

/-! The second height coordinate determines the cost over a short time
interval. The first is recovered from the equation of the slice. -/
noncomputable section
namespace ComplexWeierstrass.Slicing
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

def Section (E : Set ℝ) (f : ℝ → ℂ) (p : Param) (a : ℝ) : Prop :=
  p.1 ∈ Icc (1:ℝ) 2 ∧ p.2 ∈ Icc (1:ℝ) 2 ∧ ∀ x ∈ E, project p (track f x) = a

variable {E : Set ℝ} {f : ℝ → ℂ} {p : Param} {a α C : ℝ}

private theorem product_bound {s v : ℝ} (h : s ∈ Icc (1:ℝ) 2) :
    |s*v| ≤ 2*|v| := by
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans h.1)]
  exact mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)

theorem project_holder (_hC : 0 < C) (hα : α ≤ 1) (hp : p.1 ∈ Icc (1:ℝ) 2)
    (hp' : p.2 ∈ Icc (1:ℝ) 2)
    (h : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C*|x-y|^α) :
    ∀ x y, |x-y| ≤ 1 → dist ((project p ∘ track f) x) ((project p ∘ track f) y) ≤
      (3*C+2)*|x-y|^α := by
  intro x y hxy
  rw [Real.dist_eq]
  have hr := (Complex.abs_re_le_norm _).trans (h x y hxy)
  have hi := (Complex.abs_im_le_norm _).trans (h x y hxy)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  simp only [Function.comp_apply,project,track]
  rw [show (f x).re + p.1*x + p.2*(f x).im - ((f y).re + p.1*y + p.2*(f y).im) =
    (f x).re - (f y).re + p.1*(x-y) + p.2*((f x).im-(f y).im) by ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hr (product_bound hp))) (product_bound hp')).trans ?_)
  linarith [Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hα]

theorem Section.height_bound (H : Section E f p a) :
    dimH (spaceGraph f E) ≤ dimH (f '' E) := by
  let g (z : ℂ) : Space := ((a-z.re-p.2*z.im)/p.1,z)
  have hp := H.1
  have hp0 : 0 < p.1 := zero_lt_one.trans_le hp.1
  have hg : LipschitzWith 3 g := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Prod.dist_eq]
    change max (dist ((a-z.re-p.2*z.im)/p.1) ((a-w.re-p.2*w.im)/p.1)) (dist z w) ≤ _
    rw [show (↑(3:ℝ≥0):ℝ) = 3 by norm_num]
    refine max_le ?_ (le_mul_of_one_le_left dist_nonneg (by norm_num))
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos hp0,div_le_iff₀ hp0]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hp.1)
    rw [show a-z.re-p.2*z.im-(a-w.re-p.2*w.im) =
      (w-z).re+p.2*(w-z).im by simp only [Complex.sub_re,Complex.sub_im];ring]
    refine (abs_add_le _ _).trans ((add_le_add (Complex.abs_re_le_norm _)
      (product_bound H.2.1)).trans ?_)
    rw [dist_comm,dist_eq_norm]
    linarith [Complex.abs_im_le_norm (w-z)]
  refine (dimH_mono ?_).trans (hg.dimH_image_le (f '' E))
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨f x,mem_image_of_mem f hx,?_⟩
  have h := H.2.2 x hx
  simp only [project,track] at h
  exact Prod.ext ((div_eq_iff hp0.ne').mpr (by linarith)) rfl

def FibreCover (S : Set Space) (d : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ t r : ℝ, 0 < r → r ≤ 1 →
    ∃ (n : ℕ) (U : Fin n → Set Space),
      (∀ z ∈ S, dist z.1 t ≤ r → ∃ j, z ∈ U j) ∧
      (∀ j, ∀ z ∈ U j, ∀ w ∈ U j, dist z w ≤ 7*r) ∧ (n:ℝ) ≤ K*r^(-d)

theorem Section.fibres (H : Section E f p a) (hC : 0 < C) (ha : 0 < α) (ha1 : α ≤ 1)
    (h : ∀ x y, |x-y| ≤ 1 → ‖f x-f y‖ ≤ C*|x-y|^α) :
    FibreCover (spaceGraph f E) (1-α) := by
  refine ⟨2*C+1,by positivity,fun t r hr hr' => ?_⟩
  let v := (f t).im-C*r^α
  let w := 2*C*r^α
  let n := ⌊w/r⌋₊+1
  let b (i : Fin n) := v+(i:ℕ)*r
  let U (i : Fin n) := {z : Space | project p z = a ∧ dist z.1 t ≤ r ∧ z.2.im ∈ Icc (b i) (b i+r)}
  refine ⟨n,U,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ hxt
    change dist x t ≤ r at hxt
    have d := Real.dist_eq x t
    have h₀ := (Complex.abs_im_le_norm _).trans ((h x t (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (d.ge.trans hxt) ha.le) hC.le))
    rw [Complex.sub_im,abs_le] at h₀
    obtain ⟨i,hi⟩ := gridCell (x := (f x).im) (a := v) (w := w) hr
      (by unfold v w;constructor <;> linarith)
    exact ⟨i,H.2.2 x hx,hxt,hi⟩
  · rintro i z ⟨hz,ht,hz',hz''⟩ y ⟨hy,ht',hy',hy''⟩
    have dt : dist z.1 y.1 ≤ 2*r := by linarith [dist_triangle_right z.1 y.1 t]
    have di : |z.2.im-y.2.im| ≤ r := abs_le.mpr (by constructor <;> linarith)
    have dr : |z.2.re-y.2.re| ≤ 6*r := by
      have eq := hz.trans hy.symm
      unfold project at eq
      rw [show z.2.re-y.2.re = p.1*(y.1-z.1)+p.2*(y.2.im-z.2.im) by linarith]
      refine (abs_add_le _ _).trans ((add_le_add (product_bound H.1)
        (product_bound H.2.1)).trans ?_)
      rw [abs_sub_comm y.1,abs_sub_comm y.2.im,← Real.dist_eq]
      linarith
    rw [Prod.dist_eq,dist_eq_norm z.2]
    refine max_le (by linarith) ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [Complex.sub_re,Complex.sub_im]
    linarith
  · unfold n w
    rw [Nat.cast_add,Nat.cast_one,neg_sub,Real.rpow_sub hr,Real.rpow_one]
    have H' := Nat.floor_le (show 0 ≤ 2*C*r^α/r by positivity)
    have e : 1 ≤ r^α/r := (one_le_div hr).mpr (Real.self_le_rpow_of_le_one hr.le hr' ha1)
    rw [add_mul,← mul_div_assoc,one_mul]
    exact add_le_add H' e

theorem FibreCover.cover {d : ℝ} (H : FibreCover (spaceGraph f E) d) (N : Net E d) :
    PowerCover (spaceGraph f E) (2*d) := by
  obtain ⟨K,hK,H⟩ := H
  obtain ⟨B,hB,N⟩ := N
  refine ⟨7,B*K,by norm_num,by positivity,fun r hr hr' => ?_⟩
  obtain ⟨s,hs,hB'⟩ := N r hr hr'
  choose n U hU hD hN using fun i : s => H i.val r hr hr'
  refine ⟨Σ i : s, Fin (n i),inferInstance,fun i => U i.1 i.2,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hd⟩ := hs x hx
    obtain ⟨j,hj⟩ := hU ⟨t,ht⟩ (track f x) ⟨x,hx,rfl⟩ hd
    exact mem_iUnion.mpr ⟨⟨⟨t,ht⟩,j⟩,hj⟩
  · intro i
    apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hD _ _ _ hx _ hy)
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,Nat.cast_sum]
    refine (Finset.sum_le_sum (fun i _ => hN i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hB' (by positivity)).trans_eq ?_
    rw [show -(2*d) = -d + -d by ring,Real.rpow_add hr]
    ring


private theorem patch_bound {S G : Set Space} {K d u ε : ℝ} (_hd : 0 ≤ d)
    (H : ∀ t r : ℝ, 0 < r → r ≤ 1 →
      ∃ (n : ℕ) (U : Fin n → Set Space),
        (∀ z ∈ S, dist z.1 t ≤ r → ∃ j, z ∈ U j) ∧
        (∀ j, ∀ z ∈ U j, ∀ w ∈ U j, dist z w ≤ 7*r) ∧ (n:ℝ) ≤ K*r^(-d))
    (μ : Measure Space) [IsFiniteMeasure μ] (sub : G ⊆ S)
    (mass : ∀ z ∈ G, ∀ r : ℝ, 0 < r → r < ε → (μ (ball z r)).toReal ≤ r^(u+d))
    (x r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (hrε : 8*r < ε) :
    (((μ.restrict G).map Prod.fst) (ball x r)).toReal ≤ (K * 8^(u+d))*r^u := by
  obtain ⟨n,U,hU,hD,hN⟩ := H x r hr hr'
  let A (i : Fin n) := U i ∩ G
  have bound (i : Fin n) : μ (A i) ≤ ENNReal.ofReal ((8*r)^(u+d)) := by
    by_cases h : (A i).Nonempty
    · obtain ⟨z,hz,hg⟩ := h
      have ha : A i ⊆ ball z (8*r) := fun w hw =>
        mem_ball.mpr ((hD i w hw.1 z hz).trans_lt (by linarith))
      refine (measure_mono ha).trans ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (mass z hg _ (by positivity) hrε)
    · rw [not_nonempty_iff_eq_empty.mp h,measure_empty]
      exact bot_le
  have cover : Prod.fst ⁻¹' ball x r ∩ G ⊆ ⋃ i, A i := by
    rintro z ⟨hz,hg⟩
    obtain ⟨i,hi⟩ := hU z (sub hg) (mem_ball.mp hz).le
    exact mem_iUnion.mpr ⟨i,hi,hg⟩
  rw [Measure.map_apply measurable_fst measurableSet_ball,
    Measure.restrict_apply (measurable_fst measurableSet_ball)]
  have he := (measure_mono cover).trans ((measure_iUnion_fintype_le μ A).trans
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => bound i)))
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at he
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hr.le]
  have eq : r^(-d)*r^(u+d) = r^u := by rw [← Real.rpow_add hr,show -d+(u+d) = u by ring]
  linear_combination K*8^(u+d)*eq

theorem FibreCover.time_mass {S : Set Space} {d : ℝ} (hd : 0 < d) (H : FibreCover S d)
    {μ : Measure Space} [IsFiniteMeasure μ] (full : ∀ᵐ z ∂μ, z ∈ S)
    (hμ : SmallBalls μ (2*d)) : SmallBalls (μ.map Prod.fst) d := by
  obtain ⟨K,hK,H⟩ := H
  intro t ht ht'
  obtain ⟨u,hu,hu'⟩ := exists_between ht'
  let G (n : ℕ) := {z ∈ S | ∀ r : ℝ, 0 < r → r < 1/(n+1:ℝ) →
    (μ (ball z r)).toReal ≤ r^(u+d)}
  have hm : ∀ᵐ z ∂μ, z ∈ ⋃ n, G n := by
    filter_upwards [full,hμ (u+d) (by linarith) (by linarith)] with z hz h
    obtain ⟨ε,hε,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < ε from hε)
    exact mem_iUnion.mpr ⟨n,hz,fun r h h' => hb ⟨h,h'.trans hn⟩⟩
  let ν := μ.map Prod.fst
  have dom : ν ≤ Measure.sum (fun n => (μ.restrict (G n)).map Prod.fst) := by
    have le : μ ≤ Measure.sum (fun n => μ.restrict (G n)) :=
      (Measure.restrict_eq_self_of_ae_mem hm).symm.le.trans Measure.restrict_iUnion_le
    simpa only [Measure.map_sum measurable_fst.aemeasurable] using Measure.map_mono le measurable_fst
  apply (ae_mono dom)
  apply Measure.ae_sum_iff.mpr
  intro n
  let σ := (μ.restrict (G n)).map Prod.fst
  filter_upwards [local_compare ν σ] with x hx
  obtain ⟨B,hB,h⟩ := hx
  filter_upwards [h,Ioo_mem_nhdsGT (by positivity : 0 < 1/(n+1:ℝ)/16),
    absorb hu (B*(K*8^(u+d))*2^u)] with r hr h' ha
  have hr0 := h'.1
  have hr1 : 1/(n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have he := patch_bound (G := G n) (ε := 1/(n+1:ℝ)) (u := u) hd.le H μ
    (fun _ hz => hz.1) (fun _ hz => hz.2) x (2*r) (by positivity)
    (by linarith [h'.2]) (by linarith [h'.2])
  refine hr.trans ((mul_le_mul_of_nonneg_left he hB.le).trans (le_trans ?_ ha))
  rw [Real.mul_rpow (by norm_num) (show 0 ≤ r from le_of_lt hr0)]
  exact le_of_eq (by ring)

end ComplexWeierstrass.Slicing
