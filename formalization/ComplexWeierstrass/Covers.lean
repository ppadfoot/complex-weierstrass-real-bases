import ComplexWeierstrass.Bounds
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Scale by scale bounds on covering numbers, with constants independent of the mesh. -/
noncomputable section
namespace ComplexWeierstrass
open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def PowerCover (T : Set X) (d : ℝ) : Prop :=
  ∃ D K : ℝ, 1 ≤ D ∧ 0 ≤ K ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ (ι : Type) (_ : Fintype ι) (cover : ι → Set X), T ⊆ ⋃ i, cover i ∧
      (∀ i, ediam (cover i) ≤ ENNReal.ofReal (D*r)) ∧ (Fintype.card ι : ℝ) ≤ K * r ^ (-d)

theorem PowerCover.mono {T U : Set X} {d : ℝ} (H : PowerCover T d) (sub : U ⊆ T) :
    PowerCover U d := by
  obtain ⟨D,K,hD,hK,H⟩ := H
  refine ⟨D,K,hD,hK,?_⟩
  intro r hr hr'
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := H r hr hr'
  exact ⟨ι,fi,c,sub.trans hc,hd,hN⟩

theorem PowerCover.image {T : Set X} {d : ℝ} (H : PowerCover T d)
    {f : X → Y} (hf : LipschitzWith 1 f) : PowerCover (f '' T) d := by
  obtain ⟨D,K,hD,hK,H⟩ := H
  refine ⟨D,K,hD,hK,?_⟩
  intro r hr hr'
  obtain ⟨ι,fi,c,hc,hd,hN⟩ := H r hr hr'
  refine ⟨ι,fi,fun i => f '' c i,?_,?_,hN⟩
  · rw [← Set.image_iUnion]
    exact image_mono hc
  · intro i
    exact (hf.ediam_image_le _).trans (by simpa using hd i)

theorem PowerCover.min {T : Set X} {a b : ℝ} (H : PowerCover T a) (H' : PowerCover T b) :
    PowerCover T (min a b) := by
  rcases le_total a b with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem grid_card {w r : ℝ} (hw : 0 ≤ w) (hr : 0 < r) (hr1 : r ≤ 1) :
    ((⌊w/r⌋₊+1 : ℕ) : ℝ) ≤ (w+1)/r := by
  push_cast
  have h := Nat.floor_le (by positivity : 0 ≤ w/r)
  have j : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by linarith)
  rw [add_div]
  exact add_le_add h j

theorem plane_cover {T : Set ℂ} (ht : Bornology.IsBounded T) : PowerCover T 2 := by
  obtain ⟨C,hC⟩ := ht.exists_norm_le
  let w := 2*|C|
  have hw : 0 ≤ w := by unfold w; positivity
  refine ⟨2,(w+1)^2,by norm_num,by positivity,?_⟩
  intro r hr hr1
  let P := ⌊w/r⌋₊+1
  let l (i : Fin P) := -|C|+(i:ℕ)*r
  refine ⟨Fin P × Fin P,inferInstance,fun ij => square (l ij.1) (l ij.2) r,?_,
    fun i => square_ediam _ _ _,?_⟩
  · intro z hz
    have H {x : ℝ} (hx : |x| ≤ ‖z‖) : x ∈ Icc (-|C|) (-|C|+w) := by
      rw [show -|C|+w=|C| by unfold w;ring]
      exact abs_le.mp (hx.trans ((hC z hz).trans (le_abs_self _)))
    obtain ⟨i,hi⟩ := gridCell hr (H (Complex.abs_re_le_norm _))
    obtain ⟨j,hj⟩ := gridCell hr (H (Complex.abs_im_le_norm _))
    exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  · have g : (P:ℝ) ≤ (w+1)/r := grid_card hw hr hr1
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.rpow_neg hr.le,Real.rpow_two]
    exact (mul_le_mul g g (by positivity) (by positivity)).trans_eq (by ring)

theorem time_cover {f : ℝ → Y} {a C u w : ℝ} (ha : 0 < a) (hC : 1 ≤ C) (hw : 0 ≤ w)
    (H : ∀ x ∈ Icc u (u+w), ∀ y ∈ Icc u (u+w), |x-y| ≤ 1 → dist (f x) (f y) ≤ C*|x-y|^a) :
    PowerCover (f '' Icc u (u+w)) (1/a) := by
  have hc : 0 ≤ C := by linarith
  refine ⟨C,w+1,hC,by positivity,?_⟩
  intro r hr hr1
  let l := r ^ a⁻¹
  have hl : 0 < l := Real.rpow_pos_of_pos hr _
  have hl1 : l ≤ 1 := Real.rpow_le_one hr.le hr1 (by positivity)
  let P := ⌊w/l⌋₊+1
  let L (i : Fin P) := u+(i:ℕ)*l
  let T (i : Fin P) := Icc u (u+w) ∩ Icc (L i) (L i + l)
  refine ⟨Fin P,inferInstance,fun i => f '' T i,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := gridCell hl hx
    exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,rfl⟩
  · intro i
    apply Metric.ediam_le
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩ _ ⟨y,⟨hy,hy'⟩,rfl⟩
    have h : |x-y| ≤ l := by
      apply abs_le.mpr
      constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    apply (H _ hx _ hy (h.trans hl1)).trans
    apply mul_le_mul_of_nonneg_left _ hc
    exact (Real.rpow_le_rpow (abs_nonneg _) h ha.le).trans_eq (Real.rpow_inv_rpow hr.le ha.ne')
  · rw [Fintype.card_fin,one_div,Real.rpow_neg hr.le,← div_eq_mul_inv]
    exact grid_card hw hl hl1

theorem graph_covers {f : ℝ → ℂ} {a C u w : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hC : 0 ≤ C)
    (hw : 0 ≤ w) (H : ∀ x ∈ Icc u (u+w), ∀ y ∈ Icc u (u+w),
        |x-y| ≤ 1 → ‖f x-f y‖ ≤ C*|x-y|^a) :
    PowerCover (spaceGraph f (Icc u (u+w))) (min (3-2*a) (1/a)) := by
  apply PowerCover.min
  · refine ⟨2,(w+1)*(2*C+1)^2,by norm_num,by positivity,?_⟩
    intro r hr hr1
    obtain ⟨P,Q,c,hd,hcover,hN⟩ := holder_cube_cover f hC ha.le ha1 hr hr1 u w hw H
    refine ⟨Fin P × Fin Q × Fin Q,inferInstance,c,hcover,hd,?_⟩
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,show -(3-2*a)=2*a-3 by ring]
    exact hN
  · apply time_cover ha (show 1 ≤ 1+C by linarith) hw
    intro x hx y hy hxy
    rw [Prod.dist_eq,add_mul,one_mul]
    change max (dist x y) (dist (f x) (f y)) ≤ _
    rw [Real.dist_eq,dist_eq_norm]
    exact max_le ((Real.self_le_rpow_of_le_one (abs_nonneg _) hxy ha1).trans
      (le_add_of_nonneg_right (by positivity))) ((H x hx y hy hxy).trans
        (le_add_of_nonneg_left (by positivity)))

theorem curve_covers {b a d : ℝ} (hb : 1 < b) (hd : 0 < d) (hd1 : d < 1)
    (hda : d ≤ a) (θ : ℕ → ℝ) {g : ℝ → ℂ} (hg : LocallyLipschitz g)
    {E : Set ℝ} (hE : Bornology.IsBounded E) :
    PowerCover ((curve b a θ + g) '' E) (min 2 (1/d)) ∧
    PowerCover (spaceGraph (curve b a θ + g) E) (min (3-2*d) (1/d)) := by
  obtain ⟨R,hR⟩ := hE.exists_norm_le
  let u := -|R|
  let w := 2*|R|
  have hw : 0 ≤ w := by unfold w;positivity
  let I := Icc u (u+w)
  have hI : IsCompact I := isCompact_Icc
  have sub : E ⊆ I := by
    intro x hx
    have h := hR _ hx
    rw [Real.norm_eq_abs] at h
    change x ∈ Icc (-|R|) (u+w)
    rw [show u+w=|R| by unfold u w;ring]
    exact abs_le.mp (h.trans (le_abs_self _))
  obtain ⟨C,hC,H⟩ := curve_holder hb hd hd1 hda
  obtain ⟨K,hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hI
  let f := curve b a θ + g
  have hf : Continuous f := (continuous_curve hb (hd.trans_le hda) θ).add hg.continuous
  have estimate : ∀ x ∈ I, ∀ y ∈ I, |x-y| ≤ 1 → ‖f x-f y‖ ≤ (C+K)*|x-y|^d := by
    intro x hx y hy hxy
    unfold f
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add (H θ x y hxy)
    rw [← dist_eq_norm]
    apply (hK.dist_le_mul x hx y hy).trans
    rw [Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) hxy hd1.le) K.2
  have joint := graph_covers hd hd1.le (by positivity : 0 ≤ C + K) hw estimate
  refine ⟨PowerCover.min (plane_cover ((hI.image hf).isBounded.subset (image_mono sub))) ?_,
    joint.mono (image_mono sub)⟩
  have proj : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one,one_mul,Prod.dist_eq]; exact le_max_right _ _
  have lifted := joint.image proj
  rw [spaceGraph,image_image] at lifted
  obtain ⟨D,L,hD,hL,B⟩ := lifted
  refine ⟨D,L,hD,hL,?_⟩
  intro r hr hr1
  obtain ⟨ι,fi,c,hc,diam,hN⟩ := B r hr hr1
  refine ⟨ι,fi,c,(image_mono sub).trans hc,diam,hN.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1
    (neg_le_neg (min_le_right _ _))) hL

end ComplexWeierstrass
