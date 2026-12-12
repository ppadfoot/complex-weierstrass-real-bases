import ComplexWeierstrass.BoundaryWindow
import ComplexWeierstrass.ResponseChoose

/-! The coarse time tests hold at all sufficiently deep height scales once the time scale has been fixed. -/
noncomputable section
namespace ComplexWeierstrass.Boundary
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate Response
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Return

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {A d : ℝ}

def controlled (b l A : ℝ) (N m : ℕ) :=
  {z : Base | prefixInfo b l N m (z.1+phaseOrbit b z.2) < N*A}

theorem controlled_meas (hb : 1 < b) (l A : ℝ) (N m : ℕ) :
    MeasurableSet (controlled b l A N m) := by
  have H : Measurable (fun z : Base => z.1+phaseOrbit b z.2) := window_meas b 0
  exact measurableSet_lt ((prefix_meas hb l N m).comp H) measurable_const

theorem nested_large {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {E : ℕ → ℕ → Set X} (hd : d < 1)
    (many : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, ∀ᶠ m in atTop, x ∈ E N m) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, d ≤ μ.real (E N m) := by
  let G (N m : ℕ) := ⋂ j, ⋂ (_ : m ≤ j), E N j
  have mono (N : ℕ) : Monotone (G N) := fun _ _ h x hx =>
    mem_iInter.mpr fun j => mem_iInter.mpr fun hj =>
      mem_iInter.mp (mem_iInter.mp hx j) (h.trans hj)
  have he : ∀ᵐ x ∂μ, ∀ᶠ N in atTop, x ∈ ⋃ m, G N m := by
    filter_upwards [many] with x hx
    filter_upwards [hx] with N hn
    obtain ⟨m,hm⟩ := eventually_atTop.mp hn
    exact mem_iUnion.mpr ⟨m,mem_iInter.mpr fun j => mem_iInter.mpr (hm j)⟩
  obtain ⟨v,hv,hv'⟩ := exists_between hd
  filter_upwards [large_tol hv' he] with N hN
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop (μ:=μ) (mono N))
  filter_upwards [ht.eventually (lt_mem_nhds (hv.trans_le hN))] with m h
  exact (le_of_lt h).trans (measureReal_mono (show G N m ⊆ E N m from fun _ hx =>
    mem_iInter.mp (mem_iInter.mp hx m) le_rfl))

theorem time_tests (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (ha : rate P b l < A) (hd : d < 1) :
    ∀ᶠ N in atTop, ∀ᶠ m in atTop, d ≤ (P.prod Fibres.length).real (controlled b l A N m) := by
  apply nested_large hd
  exact (window_law b erg inv 0).quasiMeasurePreserving.ae (prefix_limit hb hl hl' erg inv ha)

end ComplexWeierstrass.Boundary
