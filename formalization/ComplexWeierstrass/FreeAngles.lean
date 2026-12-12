import ComplexWeierstrass.CirclePair
import ComplexWeierstrass.Simultaneous

/-! Free coordinate rotations for a transcendental base. Relative angles
are tested against one reference harmonic. -/
noncomputable section
namespace ComplexWeierstrass.Pair
open Weierstrass MeasureTheory Set Metric Transfer
open scoped ENNReal Topology

local instance (b : ℝ) : MeasurableSpace (phaseGroup b) := borel _
local instance (b : ℝ) : BorelSpace (phaseGroup b) := ⟨rfl⟩

def amp (b l u : ℝ) (i : ℤ) := 2*l^i * Real.sin (Real.pi*(b^i*u))
def arg (b u : ℝ) (V : PhaseTorus) (i : ℤ) := V i + ↑(b^i*u/2+1/4:ℝ)
def value (b l u : ℝ) (V : PhaseTorus) : ℂ :=
  ⟨circleIncrement b l V u,circleIncrement b l (offset V) u⟩

private def term (b l u : ℝ) (V : PhaseTorus) (i : ℤ) :=
  (amp b l u i:ℂ)*wave (arg b u V i)

private def liftTurn (s : Angle) : ℝ := AddCircle.equivIco 1 0 s

private theorem component (b l u : ℝ) (V : PhaseTorus) (j : ℤ) :
    incrementTerm b l (fun i => liftTurn (V i)) u j =
      amp b l u j * harmonicCos (arg b u V j) := by
  let x := liftTurn (V j)
  have he : (x : Angle) = V j := AddCircle.coe_equivIco
  unfold arg
  rw [← he, ← AddCircle.coe_add, harmonicCos_coe, incrementTerm, Real.cos_sub_cos]
  change l^j * (-2 * Real.sin ((2*Real.pi*(x+b^j*u)+2*Real.pi*x)/2) *
    Real.sin ((2*Real.pi*(x+b^j*u)-2*Real.pi*x)/2)) = _
  rw [show 2*Real.pi*(x+(b^j*u/2+1/4)) =
    ((2*Real.pi*(x+b^j*u)+2*Real.pi*x)/2)+Real.pi/2 by ring,
    Real.cos_add_pi_div_two,
    show (2*Real.pi*(x+b^j*u)-2*Real.pi*x)/2=Real.pi*(b^j*u) by ring]
  unfold amp
  ring

private theorem both {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (u : ℝ) (V : PhaseTorus) : HasSum (term b l u V) (value b l u V) := by
  apply (Complex.hasSum_iff _ _).mpr
  constructor
  · have eq (j : ℤ) : (term b l u V j).re =
        incrementTerm b l (fun i => liftTurn (V i)) u j := by
      rw [component,term,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,wave_re]
    simp_rw [eq]
    exact (summable_incrementTerm hb hl hl' _ _).hasSum
  · have eq (j : ℤ) : (term b l u V j).im =
        incrementTerm b l (fun i => liftTurn (offset V i)) u j := by
      rw [component,term,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      have h : arg b u (offset V) j = arg b u V j - ↑(1/4:ℝ) := by
        unfold arg offset;abel
      rw [h]
      obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (arg b u V j)
      rw [← hx,← AddCircle.coe_sub,harmonicCos_coe,wave_coe,Complex.exp_ofReal_mul_I_im,
        show 2*Real.pi*(x-1/4) = 2*Real.pi*x-Real.pi/2 by ring,Real.cos_sub_pi_div_two]
    simp_rw [eq]
    exact (summable_incrementTerm hb hl hl' _ _).hasSum

def shift (i j : ℤ) (p : Angle × Angle) : PhaseTorus :=
  fun k => if k=i then p.2 else if k=j then p.2+p.1 else 0

def align (b u : ℝ) (V : PhaseTorus) (i j : ℤ) : Angle × Angle :=
  (arg b u V j - arg b u V i,arg b u V i)

private theorem decomposition {b l : ℝ} (hb : 1 < b) (hl : b⁻¹ < l) (hl' : l < 1)
    (u : ℝ) (V : PhaseTorus) {i j : ℤ} (hij : i ≠ j) :
    ∃ D : ℂ, ∀ p : Angle × Angle,
      value b l u (V+shift i j p) =
      D+wave (align b u V i j + p).2 *
        ((amp b l u i:ℂ)+amp b l u j*wave (align b u V i j+p).1) := by
  let S : Finset ℤ := {i,j}
  refine ⟨∑' k : {k // k ∉ S}, term b l u V k,fun p => ?_⟩
  let W := V+shift i j p
  have H := both hb hl hl' u W
  rw [← H.tsum_eq,← H.summable.sum_add_tsum_subtype_compl S,add_comm]
  apply congrArg₂ (· + ·)
  · apply tsum_congr
    rintro ⟨k,hk⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [term,arg,W,shift,hk.1,hk.2]
  · have e : arg b u W i = (align b u V i j+p).2 := by
      simp [W,arg,shift,align];abel
    have e' : arg b u W j = (align b u V i j+p).2+(align b u V i j+p).1 := by
      simp [W,arg,shift,align,hij.symm];abel
    unfold S
    rw [Finset.sum_pair hij,term,term,e,e',wave_add]
    ring

variable {b : ℝ} (hb : 1 < b) (ht : Transcendental ℤ b)
include hb ht

private theorem average {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (v : X → PhaseTorus) (hv : Continuous v) (E : Set PhaseTorus) (hE : MeasurableSet E)
    (ω : PhaseTorus) :
    phaseHaar b {z : phaseGroup b | ω+z.val ∈ E} =
    ∫⁻ z : phaseGroup b, ν {x | ω+z.val+v x ∈ E} ∂phaseHaar b := by
  let rot (x : X) : phaseGroup b :=
    ⟨v x, by rw [phaseGroup_eq_top_of_transcendental (zero_lt_one.trans hb).ne' ht]; trivial⟩
  let : IsProbabilityMeasure (phaseHaar b) := ⟨phaseHaar_univ b⟩
  let : Measure.IsAddLeftInvariant (phaseHaar b) := by unfold phaseHaar;infer_instance
  let : SecondCountableTopology PhaseTorus := by unfold PhaseTorus;infer_instance
  let : SecondCountableTopology (phaseGroup b) := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableAdd₂ (phaseGroup b) := ⟨continuous_add.measurable⟩
  let U := {z : phaseGroup b | ω+z.val ∈ E}
  have mu : MeasurableSet U := (continuous_const.add continuous_subtype_val).measurable hE
  have mr : Measurable rot := (Continuous.subtype_mk hv _).measurable
  let A := {p : X × phaseGroup b | rot p.1 + p.2 ∈ U}
  have ma : MeasurableSet A := ((mr.comp measurable_fst).add measurable_snd) mu
  have e : ν.prod (phaseHaar b) A = phaseHaar b U := by
    rw [Measure.prod_apply ma]
    have eq (x : X) : phaseHaar b (Prod.mk x ⁻¹' A) = phaseHaar b U :=
      measure_preimage_add _ (rot x) U
    simp_rw [eq]
    simp
  change phaseHaar b U = _
  rw [← e,Measure.prod_apply_symm ma]
  apply lintegral_congr
  intro z
  congr 1
  ext x
  change ω+(v x+z.val) ∈ E ↔ ω+z.val+v x ∈ E
  rw [add_comm (v x),add_assoc]

omit hb ht in
private theorem ma_angle (b u : ℝ) (i j : ℤ) :
    Measurable (fun V => (align b u V i j).1) := by
  unfold align arg
  exact ((measurable_pi_apply j).add measurable_const).sub
    ((measurable_pi_apply i).add measurable_const)

private theorem discard (u : ℝ) (ω : PhaseTorus) (i : ℤ)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset ℤ) (hi : i ∉ S) :
    phaseHaar b {z : phaseGroup b | ∀ j ∈ S, (align b u (ω+z.val) i j).1 ∉ regularPhase δ}
      ≤ ENNReal.ofReal (4*δ)^S.card := by
  let μ := phaseHaar b
  let : IsProbabilityMeasure μ := ⟨phaseHaar_univ b⟩
  let B (T : Finset ℤ) := {V | ∀ j ∈ T, (align b u V i j).1 ∉ regularPhase δ}
  have mb (T) : MeasurableSet (B T) := by
    simp only [B,ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      ((ma_angle b u i j) (measurableSet_regularPhase δ)).compl
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have hi' : i ≠ j ∧ i ∉ S := by simpa using hi
    let shiftOne (x : Angle) : PhaseTorus := fun k => if k=j then x else 0
    have hc : Continuous shiftOne := by
      apply continuous_pi
      intro k
      by_cases h : k = j <;> simp [shiftOne,h,continuous_const,continuous_id']
    let E := {z : phaseGroup b | ω+z.val ∈ B S}
    have me : MeasurableSet E := (continuous_const.add continuous_subtype_val).measurable (mb S)
    have eq (k : ℤ) (V : PhaseTorus) (x : Angle) :
        (align b u (V+shiftOne x) i k).1 =
          (align b u V i k).1 + (if k=j then x else 0) := by
      simp only [align,arg,Pi.add_apply,shiftOne,if_neg hi'.1]
      abel
    change μ {z : phaseGroup b | ω+z.val ∈ B (insert j S)} ≤ _
    rw [average hb ht circleUniform shiftOne hc _ (mb _) ω]
    have localB (z : phaseGroup b) :
        circleUniform {x | ω+z.val+shiftOne x ∈ B (insert j S)} ≤
          E.indicator (fun _ => ENNReal.ofReal (4*δ)) z := by
      by_cases h : z ∈ E
      · rw [indicator_of_mem h]
        refine (measure_mono (t := ((align b u (ω+z.val) i j).1 + ·) ⁻¹' (regularPhase δ)ᶜ)
          ?_).trans ?_
        · intro x hx
          have hx' := hx j (Finset.mem_insert_self _ _)
          rwa [eq,if_pos rfl] at hx'
        · rw [measure_preimage_add];exact harmonic_bad_mass _ hδ.le
      · rw [indicator_of_notMem h]
        have e : {x | ω+z.val+shiftOne x ∈ B (insert j S)} = ∅ := by
          refine eq_empty_of_forall_notMem fun x hx => h ?_
          intro k hk
          have e := hx k (Finset.mem_insert_of_mem hk)
          rwa [eq, if_neg (show k ≠ j from fun he => hj (he ▸ hk)),add_zero] at e
        rw [e,measure_empty]
    refine (lintegral_mono localB).trans ?_
    rw [lintegral_indicator me,setLIntegral_const,Finset.card_insert_of_notMem hj,pow_succ']
    exact mul_le_mul_right (ih hi'.2) _


omit hb ht in
theorem value_meas (b l : ℝ) :
    Measurable (fun z : PhaseTorus × ℝ => value b l z.2 z.1) := by
  have H := measurable_circleIncrement b l
  have H' := H.comp ((continuous_offset.measurable.comp measurable_fst).prodMk measurable_snd)
  simp only [Function.comp_def] at H'
  simp only [value,Complex.mk_eq_add_mul_I]
  exact (Complex.continuous_ofReal.measurable.comp H).add
    ((Complex.continuous_ofReal.measurable.comp H').mul measurable_const)

private theorem pair_at {l : ℝ} (hl : b⁻¹ < l) (hl' : l < 1)
    (u : ℝ) (ω : PhaseTorus) {i j : ℤ} (hij : i ≠ j)
    {A δ r : ℝ} (hA : 0 < A) (hi : A ≤ |amp b l u i|) (hj : A ≤ |amp b l u j|)
    (hδ : 0 < δ) (hr : 0 < r) :
    phaseHaar b {z : phaseGroup b | (align b u (ω+z.val) i j).1 ∈ regularPhase δ ∧
        ‖value b l u (ω+z.val)‖ ≤ r} ≤ ENNReal.ofReal (4*r^2/(A^2*δ)) := by
  let E := {V | (align b u V i j).1 ∈ regularPhase δ ∧ ‖value b l u V‖ ≤ r}
  have mV : Measurable (fun V => value b l u V) := by
    have H := (value_meas b l).comp (show Measurable (fun V : PhaseTorus => (V,u)) from
      measurable_id.prodMk measurable_const)
    simpa only [Function.comp_def] using H
  have mE : MeasurableSet E := ((ma_angle b u i j) (measurableSet_regularPhase δ)).inter
    (measurableSet_le mV.norm measurable_const)
  have hc : Continuous (shift i j) := by
    apply continuous_pi
    intro k
    unfold shift
    split_ifs <;> fun_prop
  let ν := circleUniform.prod circleUniform
  change phaseHaar b {z : phaseGroup b | ω+z.val ∈ E} ≤ _
  rw [average hb ht ν _ hc _ mE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (4*r^2/(A^2*δ))) ?_).trans_eq (by simp [phaseHaar_univ])
  intro z
  let V := ω+z.val
  obtain ⟨D,hD⟩ := decomposition hb hl hl' u V hij
  let F := {p : Angle × Angle | p.1 ∈ regularPhase δ ∧
    ‖D+wave p.2*((amp b l u i:ℂ)+amp b l u j*wave p.1)‖ ≤ r}
  have eq : {x | V+shift i j x ∈ E} = (align b u V i j+·) ⁻¹' F := by
    ext x
    have e : (align b u (V+shift i j x) i j).1 = (align b u V i j+x).1 := by
      simp only [align,arg,Pi.add_apply,shift,if_pos,if_neg hij.symm,Prod.fst_add]
      abel
    simp only [E,F,mem_ofPred_eq,mem_preimage,e,hD]
  change ν {x | V+shift i j x ∈ E} ≤ _
  rw [eq,measure_preimage_add]
  exact pair_concentration D hA hi hj hδ hr

theorem band {l : ℝ} (hl : b⁻¹ < l) (hl' : l < 1)
    (u : ℝ) (ω : PhaseTorus) (i : ℤ) (S : Finset ℤ) (hi : i ∉ S)
    {A δ r : ℝ} (hA : 0 < A) (active : ∀ j ∈ insert i S, A ≤ |amp b l u j|)
    (hδ : 0 < δ) (hr : 0 < r) :
    phaseHaar b {z : phaseGroup b | ‖value b l u (ω+z.val)‖ ≤ r} ≤
      ENNReal.ofReal (4*δ)^S.card + S.card • ENNReal.ofReal (4*r^2/(A^2*δ)) := by
  let E (j : ℤ) := {z : phaseGroup b | (align b u (ω+z.val) i j).1 ∈ regularPhase δ ∧
        ‖value b l u (ω+z.val)‖ ≤ r}
  let B := {z : phaseGroup b | ∀ j ∈ S, (align b u (ω+z.val) i j).1 ∉ regularPhase δ}
  have sub : {z : phaseGroup b | ‖value b l u (ω+z.val)‖ ≤ r} ⊆ B ∪ ⋃ j ∈ S, E j := by
    intro z hz
    by_cases h : z ∈ B
    · exact Or.inl h
    · unfold B at h
      simp only [mem_ofPred_eq,not_forall,not_not] at h
      obtain ⟨j,hj,hj'⟩ := h
      exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hj',hz⟩)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add (discard hb ht u ω i hδ S hi) ((measure_biUnion_finset_le _ _).trans ?_)))
  exact Finset.sum_le_card_nsmul _ _ _ (fun j hj => pair_at hb ht hl hl' u ω
    (show i ≠ j from fun e => hi (e.symm ▸ hj)) hA (active i (Finset.mem_insert_self _ _))
    (active j (Finset.mem_insert_of_mem hj)) hδ hr)

end ComplexWeierstrass.Pair
