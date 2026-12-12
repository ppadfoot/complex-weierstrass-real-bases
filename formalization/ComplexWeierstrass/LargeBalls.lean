import ComplexWeierstrass.FiniteGain

/-! A lower bound for pair counts from large ball masses. The reference
measure bounding the size of the cover can differ from the sampled law. -/
noncomputable section
namespace ComplexWeierstrass.Past
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer
open scoped ENNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {r m : ℝ} {S T : Set X}

theorem large_ball_cover (hr : 0 < r) (hm : 0 < m)
    (H : ∀ y ∈ T, m ≤ ν.real (closedBall y r) ∧ closedBall y r ⊆ S) :
    ∃ s : Finset X, (∀ y ∈ T, ∃ z ∈ s, dist y z ≤ 2*r) ∧
      (s.card:ℝ)*m ≤ ν.real S := by
  classical
  have bound (s : Finset X) (sub : ↑s ⊆ T)
      (sep : (s : Set X).Pairwise (fun x y => 2*r < dist x y)) :
      (s.card:ℝ)*m ≤ ν.real S := by
    let B (y : X) := closedBall y r
    have d : (s : Set X).PairwiseDisjoint B := by
      intro x hx y hy hxy
      exact closedBall_disjoint_closedBall (by simpa only [two_mul] using sep hx hy hxy)
    have h : (⋃ y ∈ s, B y) ⊆ S :=
      iUnion₂_subset fun y hy => (H y (sub hy)).2
    have h' := measureReal_mono (μ:=ν) h
    rw [measureReal_biUnion_finset d (fun _ _ => measurableSet_closedBall)] at h'
    simpa using (Finset.sum_le_sum (s:=s) (fun i hi => (H i (sub hi)).1)).trans h'
  let P (n : ℕ) := ∃ s : Finset X, ↑s ⊆ T ∧
    (s : Set X).Pairwise (fun x y => 2*r < dist x y) ∧ s.card = n
  have P0 : P 0 := ⟨∅,by simp,by simp,rfl⟩
  obtain ⟨s,hs,hp,hc⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊ν.real S/m⌋₊) P0
  refine ⟨s,?_,bound s hs hp⟩
  intro x hx
  by_contra! h
  have xn : x ∉ s := by
    intro hxs
    have := h x hxs
    rw [dist_self] at this
    linarith
  have he : (↑(insert x s : Finset X) : Set X) ⊆ T := by
    rw [Finset.coe_insert];exact insert_subset hx hs
  have hi : (↑(insert x s : Finset X) : Set X).Pairwise (fun x y => 2*r < dist x y) := by
    rw [Finset.coe_insert,Set.pairwise_insert]
    exact ⟨hp,fun y hy _ => ⟨h y hy,by rw [dist_comm]; exact h y hy⟩⟩
  have H' := Nat.le_findGreatest (Nat.le_floor ((le_div_iff₀ hm).mpr (bound _ he hi)))
    (show P (insert x s).card from ⟨_,he,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem xn] at H'
  omega

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {G : Set ℝ} {f : ℝ → Plane}

theorem cover_pairs (mf : Measurable f) (g : G ⊆ Icc (0:ℝ) 1) (s : Finset Plane)
    (H : ∀ y ∈ f '' G, ∃ z ∈ s, dist y z ≤ 2*r) :
    (μ.real G)^2 ≤ (s.card:ℝ) * (μ.prod μ).real (nearPairs f (4*r)) := by
  classical
  let ι := Fin (Fintype.card s)
  let e : ι ≃ s := (Fintype.equivFin s).symm
  let A (i : ι) := Icc (0:ℝ) 1 ∩ f ⁻¹' closedBall (e i).val (2*r)
  let D := disjointed A
  have d : Pairwise (fun i j => Disjoint (D i) (D j)) := disjoint_disjointed A
  have ma (i : ι) : MeasurableSet (A i) := measurableSet_Icc.inter (mf measurableSet_closedBall)
  have md (i : ι) : MeasurableSet (D i) := by
    rw [show D i = disjointed A i from rfl,disjointed_apply,Finset.sup_eq_iSup]
    exact (ma i).diff (MeasurableSet.biUnion (Finset.countable_toSet _) (fun j _ => ma j))
  have sub : G ⊆ ⋃ i, D i := by
    unfold D
    rw [iUnion_disjointed]
    intro x hx
    obtain ⟨z,hz,h⟩ := H (f x) (mem_image_of_mem f hx)
    obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact mem_iUnion.mpr ⟨i,g hx,by simpa [hi,mem_closedBall] using h⟩
  let B (i : ι) := D i ×ˢ D i
  have db : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (d hij) hx.1 hy.1
  have sub' : (⋃ i, B i) ⊆ nearPairs f (4*r) := by
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hx := disjointed_subset A i hi.1
    have hy := disjointed_subset A i hi.2
    refine ⟨hx.1,hy.1,(dist_triangle_right _ _ (e i).val).trans ?_⟩
    have h₁ : dist (f p.1) (e i).val ≤ 2*r := hx.2
    have h₂ : dist (f p.2) (e i).val ≤ 2*r := hy.2
    linarith
  have h₀ := measureReal_mono (μ:=μ) sub
  rw [measureReal_iUnion_fintype d md] at h₀
  have h₁ := measureReal_mono (μ:=μ.prod μ) sub'
  rw [measureReal_iUnion_fintype db (fun i => (md i).prod (md i))] at h₁
  simp only [B,measureReal_prod_prod,← pow_two] at h₁
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) (fun i => μ.real (D i))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,ι,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,mul_one] at h₂
  exact (pow_le_pow_left₀ measureReal_nonneg h₀ 2).trans
    (h₂.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))

theorem mass_forces_pairs {ν : Measure Plane} [IsFiniteMeasure ν] {S : Set Plane}
    (mf : Measurable f) (g : G ⊆ Icc (0:ℝ) 1) (hr : 0 < r) (hm : 0 < m)
    (H : ∀ x ∈ G, m ≤ ν.real (closedBall (f x) r) ∧ closedBall (f x) r ⊆ S) :
    (μ.real G)^2*m ≤ ν.real S * (μ.prod μ).real (nearPairs f (4*r)) := by
  obtain ⟨s,hs,hc⟩ := large_ball_cover (T:=f '' G) hr hm (ν:=ν) (S:=S) (by
    rintro _ ⟨x,hx,rfl⟩
    exact H x hx)
  refine (mul_le_mul_of_nonneg_right (cover_pairs mf g s hs) hm.le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hc measureReal_nonneg

end ComplexWeierstrass.Past
