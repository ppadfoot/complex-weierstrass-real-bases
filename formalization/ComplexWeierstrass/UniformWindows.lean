import ComplexWeierstrass.ScalarScores

/-! Compactness in the space of translated test functions is used before
the exceptional times are removed. A single set of times works for all
translations of the test by a fixed phase vector. -/
noncomputable section
namespace ComplexWeierstrass.Transfer
open Weierstrass Weierstrass.GraphWindow MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology

local instance (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩

def zoom (b : ℝ) (V : PhaseTorus) (n : ℕ) (x : ℝ) : PhaseTorus :=
  fun i => ↑(b^((n:ℤ)+i)*x) + V ((n:ℤ)+i)

theorem zoom_cont (b : ℝ) (n : ℕ) :
    Continuous (fun p : PhaseTorus × ℝ => zoom b p.1 n p.2) := by
  apply continuous_pi
  intro i
  have H : Continuous (fun p : PhaseTorus × ℝ => (↑(b^((n:ℤ)+i)*p.2) : AddCircle (1:ℝ))) :=
    continuous_quotient_mk'.comp (continuous_const.mul continuous_snd)
  exact H.add ((continuous_apply ((n:ℤ)+i)).comp (continuous_fst (X:=PhaseTorus) (Y:=ℝ)))

def windowSet (b a d t : ℝ) (q : ℕ) (f : C(PhaseTorus,ℝ)) (K : ℕ) :=
  {p : PhaseTorus × ℝ | ∀ w : PhaseTorus,
    K*t ≤ ∑ j ∈ Finset.Ico (left q d K) (right q a K), f (zoom b p.1 (q*j) p.2+w)}

theorem window_closed (b a d t : ℝ) (q : ℕ) (f : C(PhaseTorus,ℝ)) (K : ℕ) :
    IsClosed (windowSet b a d t q f K) := by
  unfold windowSet
  rw [ofPred_forall]
  exact isClosed_iInter (fun w => isClosed_le continuous_const (continuous_finsetSum _
    (fun j _ => f.continuous.comp ((zoom_cont _ _).add continuous_const))))

private theorem finite_minorants (f : C(PhaseTorus,ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset PhaseTorus, ∀ w : PhaseTorus, ∃ v ∈ S, ∀ V, f (V+v) - δ ≤ f (V+w) := by
  let F : C(PhaseTorus,C(PhaseTorus,ℝ)) := ContinuousMap.curry
    ⟨fun p : PhaseTorus × PhaseTorus => f (p.2+p.1),
      f.continuous.comp (continuous_snd.add continuous_fst)⟩
  let U (v : PhaseTorus) := F ⁻¹' ball (F v) δ
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => isOpen_ball.preimage F.continuous)
    (fun w _ => mem_iUnion.mpr ⟨w,mem_ball_self hδ⟩)
  refine ⟨S,fun w => ?_⟩
  obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp (hS (mem_univ w))
  refine ⟨v,hv,fun V => ?_⟩
  have H := (ContinuousMap.dist_apply_le_dist V).trans_lt
    (show dist (F w) (F v) < δ from mem_ball.mp h)
  change dist (f (V+w)) (f (V+v)) < δ at H
  rw [Real.dist_eq] at H
  linarith [(abs_lt.mp H).1]

theorem uniform_window {b a d t c : ℝ} (hb : 1 < b) (ha : 0 < a) (had : a < d)
    {q : ℕ} (hq : 0 < q) (f : C(PhaseTorus,ℝ))
    (hf : ∀ ω : PhaseTorus, c ≤ ∫ z : phaseGroup b, f (ω+z.val) ∂phaseHaar b)
    {δ : ℝ} (hδ : 0 < δ) (ht : t < ((q*a)⁻¹-(q*d)⁻¹)*(c-δ)) (V : PhaseTorus) :
    ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) 1), ∀ᶠ K : ℕ in atTop, (V,x) ∈ windowSet b a d t q f K := by
  let : IsProbabilityMeasure (phaseHaar b) := ⟨phaseHaar_univ b⟩
  let φ : ℤ → ℝ := fun i => AddCircle.equivIco 1 0 (V i)
  have he (n : ℕ) (x : ℝ) : (fun i => (↑(environment b φ n x i) : AddCircle (1:ℝ))) =
      zoom b V n x := by
    funext i
    unfold environment zoom
    rw [AddCircle.coe_add,show (↑(φ (n+i)) : AddCircle (1:ℝ)) = V (n+i) from AddCircle.coe_equivIco]
  obtain ⟨S,hS⟩ := finite_minorants f hδ
  let g (v : PhaseTorus) : C(PhaseTorus,ℝ) := ⟨fun U => f (U+v)-δ,
    (f.continuous.comp (continuous_id.add continuous_const)).sub continuous_const⟩
  have hg (v ω : PhaseTorus) :
      c-δ ≤ ∫ z : phaseGroup b, g v (ω+z.val) ∂phaseHaar b := by
    have hc : Continuous (fun z : phaseGroup b => f (ω+v+z.val)) :=
      f.continuous.comp (continuous_const.add continuous_subtype_val)
    have hi := hc.integrable_of_hasCompactSupport (μ := phaseHaar b) (HasCompactSupport.of_compactSpace _)
    change c-δ ≤ ∫ z : phaseGroup b, f (ω+z.val+v)-δ ∂phaseHaar b
    simp_rw [add_right_comm ω _ v]
    rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_le_sub (hf (ω+v)) le_rfl
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,← zero_add (1:ℝ)]
  have hw : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) (0+1)), ∀ v ∈ (S : Set PhaseTorus),
      ∀ᶠ K : ℕ in atTop, K*t ≤ ∑ j ∈ Finset.Ico (left q d K) (right q a K),
        g v (zoom b V (q*j) x) := by
    apply (ae_ball_iff S.countable_toSet).mpr
    intro v _
    filter_upwards [physical_window_floor hb φ hq ha had 0 (g v) (c-δ) (hg v)] with x hx
    filter_upwards [hx _ (sub_pos.mpr ht),eventually_gt_atTop 0] with K h hk
    simp only [sub_sub_cancel,he] at h
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hk)).mp h
  filter_upwards [hw] with x hx
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr hx] with K hK
  intro w
  obtain ⟨v,hv,h⟩ := hS w
  exact (hK v hv).trans (Finset.sum_le_sum (fun j _ => h _))

end ComplexWeierstrass.Transfer
