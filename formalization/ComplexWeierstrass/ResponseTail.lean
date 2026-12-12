import ComplexWeierstrass.ResponseError
import ComplexWeierstrass.Quadratic

/-! The negative modes of the bilateral series give a Lipschitz perturbation for all prescribed phases. -/
noncomputable section
namespace ComplexWeierstrass.Response
open Weierstrass Weierstrass.StripProof MeasureTheory Set Metric Transfer Filter Pair Conjugate
open scoped ENNReal NNReal Topology

variable {b l : ℝ} {c : ℂ}

def lip (b l : ℝ) := τ*(b*l)⁻¹*(1-(b*l)⁻¹)⁻¹

theorem scalar_lip (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (V : PhaseTorus) (θ : ℤ → ℝ) (hv : ∀ i, (↑(θ i) : Angle) = V i) (x y : ℝ) :
    |circleIncrement b l V y - circleIncrement b l V x -
      (series b l (fun i => θ i) y - series b l (fun i => θ i) x)| ≤ lip b l * |y-x| := by
  have he : (fun i => (↑(environment b θ 0 x i) : Angle)) = V + phaseOrbit b x := by
    funext j
    simp [environment,phaseOrbit,hv,add_comm]
  have h := physical_increment_comparison hb hl hl' θ 0 x (y-x)
  rw [← circleIncrement_of_real,he,recenter hb hl hl'] at h
  simp only [pow_zero,inv_one,one_mul,zero_add,pow_one,add_sub_cancel] at h
  exact h.trans_eq (by unfold lip τ;ring)

theorem as_curve {a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha' : a < 1) (V : PhaseTorus) :
    ∃ (θ : ℕ → ℝ) (g : ℝ → ℂ), LocallyLipschitz g ∧
      (fun x => join (planar b (b^(-a)) V x)) = curve b a θ + g := by
  let l := b^(-a)
  obtain ⟨hl,hl',_⟩ := subcritical_params hb ha ha'
  let t := Past.representative V
  have ht (i : ℤ) : (↑(t i) : Angle) = V i := AddCircle.coe_equivIco
  let θ (i : ℕ) := t i
  let g (x : ℝ) := join (planar b l V x) - curve b a θ x
  refine ⟨θ,g,?_,funext fun x => (add_sub_cancel _ _).symm⟩
  have hd := (inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hb)).mp hl
  have hd' := sub_pos.mpr (inv_lt_one_of_one_lt₀ hd)
  have pd := zero_lt_one.trans hd
  have pp : 0 ≤ 2*lip b l := by unfold lip τ l;positivity
  refine (show LipschitzWith ⟨_,pp⟩ g from LipschitzWith.of_dist_le_mul fun x y => ?_).locallyLipschitz
  have h₁ := scalar_lip hb hl hl' V t ht y x
  have h₂ := scalar_lip hb hl hl' (offset V) (fun j => t j-1/4)
    (fun j => by rw [AddCircle.coe_sub,ht];rfl) y x
  rw [dist_eq_norm,Real.dist_eq]
  change ‖g x - g y‖ ≤ 2*lip b l*|x-y|
  rw [two_mul,add_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [g,Complex.sub_re,Complex.sub_im,sub_sub_sub_comm (join _).re (curve _ _ _ _).re,
    sub_sub_sub_comm (join _).im (curve _ _ _ _).im]
  exact add_le_add h₁ h₂

theorem height_lower {a : ℝ} (hb : 1 < b) (ha : 0 < a) (ha' : a < 1)
    (H : ∀ θ, IntervalInput (track (curve b a θ)) (min (3-2*a) (1/a))) (V : PhaseTorus) :
    SmallBalls (Fibres.length.map (fun x => join (planar b (b^(-a)) V x))) (min 2 (1/a)) := by
  obtain ⟨θ,g,hg,eq⟩ := as_curve hb ha ha' V
  have hp : volume (Icc (0:ℝ) 1) ≠ 0 := by simp
  have h := rough_of_unperturbed_graph hb ha ha' θ (isBounded_Icc _ _) hp
    ((H θ).restrict (continuous_id.prodMk (continuous_curve hb ha θ)) (isBounded_Icc _ _) hp) hg
  rw [eq]
  have e : Fibres.length = lengthLaw (Icc 0 1) := by simp [Fibres.length,lengthLaw]
  rw [e]
  exact h.1.2.2.smallBalls

end ComplexWeierstrass.Response
