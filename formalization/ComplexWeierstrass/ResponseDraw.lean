import ComplexWeierstrass.ResponseObstruction
import ComplexWeierstrass.ResponseTypicalCaps

/-! A simultaneous test on phases, interval endpoints, offsets and parameter directions. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

open Past Return Slicing

abbrev Base := PhaseTorus × ℝ
abbrev Draw := ℝ × Param
def draws := Fibres.length.prod directions
instance : IsProbabilityMeasure draws := by unfold draws;infer_instance

variable {P : Measure PhaseTorus} [IsProbabilityMeasure P] {E F : Set Base}

def fine (b l : ℝ) (c : ℂ) (n : ℕ) (F : Set Base) :=
  {z : Base × Draw | (vary z.1.1 c (l^n) z.2.2,pointAt b n (z.1.2,z.2.1)) ∈ F}

theorem fine_meas (b l : ℝ) (c : ℂ) (n : ℕ) (mf : MeasurableSet F) :
    MeasurableSet (fine b l c n F) := by
  have m : Measurable (fun z : Base × Draw => vary z.1.1 c (l^n) z.2.2) := by
    have H := (cont_orbit c).measurable
    unfold vary
    apply Measurable.add (by fun_prop)
    apply H.comp
    have hj : join = fun z : Param => (z.1:ℂ) + z.2*Complex.I := by
      funext z;apply Complex.ext <;> simp [join]
    rw [hj]
    fun_prop
  exact (m.prodMk ((pointAt_meas b n).comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))) mf

theorem shifted_length {s a : ℝ} (p : 0 ≤ a) (h : a ≤ s) {G : Set ℝ}
    (mg : MeasurableSet G) (sub : G ⊆ Icc s 1) :
    Fibres.length ((fun x => x+a) ⁻¹' G) = Fibres.length G := by
  have s₁ : G ⊆ Icc 0 1 := sub.trans (Icc_subset_Icc (p.trans h) le_rfl)
  have s₂ : (fun x => x+a) ⁻¹' G ⊆ Icc 0 1 := by
    intro x hx
    have hh := sub hx
    change s ≤ x+a ∧ x+a ≤ 1 at hh
    exact ⟨by linarith,by linarith⟩
  have ms : Measurable (fun x : ℝ => x+a) := by fun_prop
  rw [Fibres.length,Measure.restrict_apply (ms mg),
    Measure.restrict_apply mg,inter_eq_self_of_subset_left s₂,inter_eq_self_of_subset_left s₁,
    show (fun x => x+a) = (fun x => a+x) by funext x;ring,measure_preimage_add]

theorem fine_mass (hb : 1 < b) (l : ℝ) (hc : complexPhaseGroup c = phaseGroup b)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (n : ℕ) (mf : MeasurableSet F) (sub : F ⊆ univ ×ˢ Icc (b^n)⁻¹ 1) :
    ((P.prod Fibres.length).prod draws) (fine b l c n F) = (P.prod Fibres.length) F := by
  have ht : ∀ᵐ z ∂draws, z.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have me := fine_meas b l c n mf
  rw [Measure.prod_apply_symm me]
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => (P.prod Fibres.length) F) ?_) (by simp)
  filter_upwards [ht] with z hz
  have h := orbit_preserving hc inv (l^n • join z.2)
  have ms := (h.prod (MeasurePreserving.id Fibres.length)).measure_preimage mf.nullMeasurableSet
  refine Eq.trans ?_ ms
  rw [Measure.prod_apply (measurable_prodMk_right me),
    Measure.prod_apply ((h.prod (MeasurePreserving.id Fibres.length)).measurable mf)]
  have pb := zero_lt_one.trans hb
  refine lintegral_congr fun V => ?_
  exact shifted_length (a:=(b^n)⁻¹*z.1) (s:=(b^n)⁻¹)
    (mul_nonneg (by positivity) hz.1) (mul_le_of_le_one_right (by positivity) hz.2)
    (measurable_prodMk_left (x:=vary V c (l^n) z.2) mf) (fun _ hx => (sub hx).2)

def ready (b : ℝ) (n : ℕ) (E : Set Base) :=
  {z : Base × Draw | (window b z.1.1 n z.1.2,z.2.1) ∈ E}

theorem ready_meas (b : ℝ) (n : ℕ) (me : MeasurableSet E) : MeasurableSet (ready b n E) :=
  (((window_meas b n).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) me

theorem window_law (b : ℝ) (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (n : ℕ) : MeasurePreserving (fun z : Base => window b z.1 n z.2) (P.prod Fibres.length) P := by
  refine ⟨window_meas b n,?_⟩
  ext G mg
  rw [Measure.map_apply (window_meas b n) mg,Measure.prod_apply_symm ((window_meas b n) mg)]
  refine Eq.trans (lintegral_congr (g:=fun _ => P G) ?_) (by simp)
  intro x
  have h : phaseOrbit b x ∈ phaseGroup b := (phaseOrbit b).range.le_topologicalClosure ⟨x,rfl⟩
  exact ((erg.toMeasurePreserving.iterate n).comp (inv ⟨_,h⟩)).measure_preimage mg.nullMeasurableSet

theorem ready_mass (b : ℝ) (erg : Ergodic phaseShift P)
    (inv : ∀ w : phaseGroup b, MeasurePreserving (fun z : PhaseTorus => z+w.val) P P)
    (n : ℕ) (me : MeasurableSet E) :
    ((P.prod Fibres.length).prod draws) (ready b n E) = (P.prod Fibres.length) E := by
  have h : MeasurePreserving (Prod.fst : Draw → ℝ) draws Fibres.length :=
    measurePreserving_fst
  exact ((window_law b erg inv n).prod h).measure_preimage me.nullMeasurableSet

end ComplexWeierstrass.Response
