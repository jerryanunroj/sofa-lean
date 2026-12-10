import SofaProof.ObtuseMono.Joint
import SofaProof.ObtuseMono.RightNull
import SofaProof.AcuteMono.RightValue
import SofaProof.RightAngle.Bridge
import SofaStatement.ChallengeObtuse

/-!
# The right limit of the obtuse five-phase area at `π / 2`

For `π / 2 < θ < θ₁` the sofa `G_θ = Gobtuse θ` is the five-phase sofa of Gerver type with the
constants of the Gerver branch (`ObtuseParameters.branch`, `.before`).  We prove
`|G_θ| → |G_{π/2}| = μ(π/2)` as `θ ↓ π / 2` (`tendsto_volume_Gobtuse`).

The argument is a dominated convergence for the indicators of the sofas, with the
description `K \ N(K)` of `mem_sofaOfArm_iff'` (cap minus wedges):

* the branch `θ ↦ (θ, φ(θ), ψ(θ), λ(θ))` is continuous at `π / 2` from the right, and the
  wall functionals `a_t`, `b_t` are jointly continuous in the parameters and the time
  (`ObtuseMono.Joint`);
* a point outside the limit sofa violates a cap or wedge constraint strictly at some time,
  which persists for `θ` near `π / 2` (`eventually_not_mem`);
* a point of the limit sofa off the null set `exc` satisfies every constraint strictly
  (`strict_of_mem`), uniformly in time by compactness, which persists as well
  (`eventually_mem`);
* the sofas near `π / 2` lie in a fixed box (`eventually_subset_box`).

At `π / 2` the sofa is Gerver's sofa (`AcuteMono.fivePhaseSofa_pi_div_two_eq`), whose area is
`μ(π / 2)` (`RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa`).
-/

noncomputable section

namespace AngledSofa.ObtuseMono

open Real Set Filter Topology MeasureTheory FivePhase FiveSofa AcuteMono

/-! ## The Gerver branch, extended to the left of `π / 2` -/

/-- The angle clamped to `[π / 2, ∞)` (named `θcl` so as not to shadow the spec's `θc`). -/
def θcl (θ : ℝ) : ℝ := max θ (π / 2)

/-- The parameters of the Gerver branch at the clamped angle. -/
def Qb (θ : ℝ) : Par := (θcl θ, obtuseFivePhaseConstants (θcl θ))

/-- The five-phase sofa along the clamped branch. -/
def Tb (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := sofaOfArm (Qb θ).1 (armQ (Qb θ))

theorem θcl_of_ge {θ : ℝ} (h : π / 2 ≤ θ) : θcl θ = θ := max_eq_left h

theorem θcl_pi_div_two : θcl (π / 2) = π / 2 := max_self _

theorem Qb_fst (θ : ℝ) : (Qb θ).1 = θcl θ := rfl

theorem pi_div_two_le_θcl (θ : ℝ) : π / 2 ≤ θcl θ := le_max_right _ _

theorem continuous_θcl : Continuous θcl := continuous_id.max continuous_const

section Branch

variable (po : ObtuseParameters)
include po

theorem continuousAt_Qb : ContinuousAt Qb (π / 2) := by
  have h2 : π / 2 < θ₂ := po.order.1.trans po.order.2.1
  have hc : ContinuousWithinAt obtuseFivePhaseConstants (Ici (π / 2)) (π / 2) :=
    (po.branch.1 _ ⟨le_rfl, h2⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE h2)
  have hc' : ContinuousAt (fun θ => obtuseFivePhaseConstants (θcl θ)) (π / 2) := by
    have := hc.comp_of_eq (continuous_θcl.continuousWithinAt (s := univ) (x := π / 2))
      (fun θ _ => pi_div_two_le_θcl θ) θcl_pi_div_two
    rwa [continuousWithinAt_univ] at this
  exact continuous_θcl.continuousAt.prodMk hc'

theorem spec_Qb {θ : ℝ} (h : θ < θ₁) :
    FivePhaseSpec (Qb θ).1 (Qb θ).2.1 (Qb θ).2.2.1 (Qb θ).2.2.2 := by
  have hm : θcl θ ∈ Ico (π / 2) θ₁ := ⟨pi_div_two_le_θcl θ, max_lt h po.order.1⟩
  rcases po.branch.2.2 (θcl θ) ⟨hm.1, hm.2.trans po.order.2.1⟩ with h' | h'
  · exact h'
  · exact absurd h'.2.1 (not_le.mpr (po.before _ hm))

theorem continuous_armQb {θ : ℝ} (h : θ < θ₁) : Continuous (armQ (Qb θ)) := by
  have hs := spec_Qb po h
  exact continuous_fivePhaseArm hs.2.1.le (by linarith [hs.1, hs.2.1, hs.2.2.1]) hs.2.2.2.2.2.1

theorem θcl_lt_pi {θ : ℝ} (h : θ < θ₁) : θcl θ < π :=
  max_lt (h.trans (po.order.2.1.trans (po.order.2.2.1.trans po.order.2.2.2)))
    (by linarith [pi_pos])

theorem mem_Tb_iff {θ : ℝ} (h : θ < θ₁) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ Tb θ ↔ InCap (Qb θ).1 (armQ (Qb θ)) (p 0) (p 1) ∧
      ∀ t ∈ Icc 0 (Qb θ).1, ¬ InWedge (Qb θ).1 (armQ (Qb θ)) t (p 0) (p 1) := by
  have h0 : 0 < (Qb θ).1 := lt_of_lt_of_le (by positivity) (pi_div_two_le_θcl θ)
  exact mem_sofaOfArm_iff' h0 (sin_pos_of_pos_of_lt_pi h0 (θcl_lt_pi po h)).ne'
    (continuous_armQb po h) p

theorem Gobtuse_eq {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < θ₁) : Gobtuse θ = Tb θ := by
  have hθ : θcl θ = θ := θcl_of_ge h0.le
  have hb := po.before θ ⟨h0.le, h1⟩
  unfold Gobtuse Tb obtuseFivePhaseSofa
  rw [if_pos (h1.trans po.order.2.1)]
  simp only [Qb, hθ]
  congr 1
  funext t
  simp only [obtuseFivePhaseArm, if_pos hb, armQ]

theorem Qb_pi_div_two : Qb (π / 2) = (π / 2, fivePhaseConstants (π / 2)) := by
  simp only [Qb, θcl_pi_div_two, po.branch.2.1]

theorem Tb_pi_div_two : Tb (π / 2) = GerverFormula.sofa := by
  rw [← fivePhaseSofa_pi_div_two_eq]
  simp only [Tb, Qb_pi_div_two po, armQ, fivePhaseSofa]

end Branch

theorem hq₀ : 0 < (Qb (π / 2)).1 ∧ (Qb (π / 2)).1 < π := by
  rw [Qb_fst, θcl_pi_div_two]; constructor <;> linarith [pi_pos]

/-! ## The wall functionals along the branch -/

/-- `a_t(x, y)` for the sofa of the clamped branch. -/
def Ab (θ t x y : ℝ) : ℝ := aval (Qb θ).1 (armQ (Qb θ)) t x y

/-- `b_t(x, y)` for the sofa of the clamped branch. -/
def Bb (θ t x y : ℝ) : ℝ := bval (Qb θ).1 (armQ (Qb θ)) t x y

/-- The constants of the five-phase sofa at the right angle. -/
abbrev c₀ : ℝ × ℝ × ℝ := fivePhaseConstants (π / 2)

/-- The standing hypotheses of the right-angle five-phase analysis at `π / 2`. -/
theorem setup₀ : RA.Setup (π / 2) c₀.1 c₀.2.1 c₀.2.2 :=
  ⟨by positivity, le_rfl, fivePhaseSpec_pi_div_two⟩

section Cont

variable (po : ObtuseParameters)
include po

theorem continuousAt_Ab_comp {X : Type*} [TopologicalSpace X] {g : X → ℝ × ℝ} {x₀ : X}
    (hg : ContinuousAt g x₀) (hg₀ : (g x₀).1 = π / 2) (h5 : |(g x₀).2| < 5) (x y : ℝ) :
    ContinuousAt (fun z => Ab (g z).1 (g z).2 x y) x₀ := by
  have hQ : ContinuousAt (fun z => (Qb (g z).1, (g z).2)) x₀ :=
    ((continuousAt_Qb po).comp_of_eq (continuous_fst.continuousAt.comp hg) hg₀).prodMk
      (continuous_snd.continuousAt.comp hg)
  show ContinuousAt ((fun w : Par × ℝ => aval w.1.1 (armQ w.1) w.2 x y) ∘
    (fun z => (Qb (g z).1, (g z).2))) x₀
  exact (continuousAt_aval_joint (q₀ := Qb (π / 2)) (t₀ := (g x₀).2) hq₀ h5 x y).comp_of_eq hQ
    (Prod.ext (congrArg Qb hg₀) rfl)

theorem continuousAt_Bb_comp {X : Type*} [TopologicalSpace X] {g : X → ℝ × ℝ} {x₀ : X}
    (hg : ContinuousAt g x₀) (hg₀ : (g x₀).1 = π / 2) (h5 : |(g x₀).2| < 5) (x y : ℝ) :
    ContinuousAt (fun z => Bb (g z).1 (g z).2 x y) x₀ := by
  have hQ : ContinuousAt (fun z => (Qb (g z).1, (g z).2)) x₀ :=
    ((continuousAt_Qb po).comp_of_eq (continuous_fst.continuousAt.comp hg) hg₀).prodMk
      (continuous_snd.continuousAt.comp hg)
  show ContinuousAt ((fun w : Par × ℝ => bval w.1.1 (armQ w.1) w.2 x y) ∘
    (fun z => (Qb (g z).1, (g z).2))) x₀
  exact (continuousAt_bval_joint (q₀ := Qb (π / 2)) (t₀ := (g x₀).2) hq₀ h5 x y).comp_of_eq hQ
    (Prod.ext (congrArg Qb hg₀) rfl)

omit po in
theorem abs_lt_five_of_mem {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) : |t| < 5 := by
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, pi_lt_four]

theorem continuousAt_Ab_fixed {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) (x y : ℝ) :
    ContinuousAt (fun θ => Ab θ t x y) (π / 2) :=
  continuousAt_Ab_comp po (g := fun θ => (θ, t)) (by fun_prop) rfl (abs_lt_five_of_mem ht) x y

theorem continuousAt_Bb_fixed {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) (x y : ℝ) :
    ContinuousAt (fun θ => Bb θ t x y) (π / 2) :=
  continuousAt_Bb_comp po (g := fun θ => (θ, t)) (by fun_prop) rfl (abs_lt_five_of_mem ht) x y

omit po in
theorem mem_Icc_scaled {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : s * θcl (π / 2) ∈ Icc 0 (π / 2) := by
  rw [θcl_pi_div_two]
  exact ⟨by nlinarith [hs.1, pi_pos], by nlinarith [hs.2, pi_pos]⟩

theorem continuousAt_Ab_scaled {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Ab z.1 (z.2 * θcl z.1) x y) (π / 2, s) :=
  continuousAt_Ab_comp po (g := fun z : ℝ × ℝ => (z.1, z.2 * θcl z.1))
    (by have := continuous_θcl; fun_prop) rfl (abs_lt_five_of_mem (mem_Icc_scaled hs)) x y

theorem continuousAt_Bb_scaled {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Bb z.1 (z.2 * θcl z.1) x y) (π / 2, s) :=
  continuousAt_Bb_comp po (g := fun z : ℝ × ℝ => (z.1, z.2 * θcl z.1))
    (by have := continuous_θcl; fun_prop) rfl (abs_lt_five_of_mem (mem_Icc_scaled hs)) x y

theorem Tb_pi_div_two' : Tb (π / 2) = fivePhaseSofa (π / 2) c₀.1 c₀.2.1 c₀.2.2 := by
  simp only [Tb, Qb_pi_div_two po, armQ, fivePhaseSofa]

theorem Ab_pi_div_two (t x y : ℝ) :
    Ab (π / 2) t x y = aval (π / 2) (fivePhaseArm (π / 2) c₀.1 c₀.2.1 c₀.2.2) t x y := by
  simp only [Ab, Qb_pi_div_two po, armQ]

theorem Bb_pi_div_two (t x y : ℝ) :
    Bb (π / 2) t x y = bval (π / 2) (fivePhaseArm (π / 2) c₀.1 c₀.2.1 c₀.2.2) t x y := by
  simp only [Bb, Qb_pi_div_two po, armQ]

omit po in
theorem mem_Icc_of_le {θ t : ℝ} (ht : t ∈ Icc 0 (Qb (π / 2)).1) : t ∈ Icc 0 (Qb θ).1 := by
  rw [Qb_fst, θcl_pi_div_two] at ht
  exact ⟨ht.1, ht.2.trans (pi_div_two_le_θcl θ)⟩

/-! ## A point outside the limit sofa is eventually outside -/

theorem eventually_not_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Tb (π / 2)) :
    ∀ᶠ θ in 𝓝 (π / 2), p ∉ Tb θ := by
  have hlt : ∀ᶠ θ in 𝓝 (π / 2), θ < θ₁ := Iio_mem_nhds po.order.1
  have hI : Icc 0 (Qb (π / 2)).1 = Icc 0 (π / 2) := by rw [Qb_fst, θcl_pi_div_two]
  rw [mem_Tb_iff po po.order.1] at hp
  by_cases hc : InCap (Qb (π / 2)).1 (armQ (Qb (π / 2))) (p 0) (p 1)
  · have : ∃ t ∈ Icc 0 (Qb (π / 2)).1, InWedge (Qb (π / 2)).1 (armQ (Qb (π / 2))) t (p 0) (p 1) := by
      by_contra h
      push Not at h
      exact hp ⟨hc, h⟩
    obtain ⟨t, ht, hw1, hw2⟩ := this
    have ht' : t ∈ Icc 0 (π / 2) := hI ▸ ht
    have e1 := (continuousAt_Ab_fixed po ht' (p 0) (p 1)).eventually (gt_mem_nhds hw1)
    have e2 := (continuousAt_Bb_fixed po ht' (p 0) (p 1)).eventually (gt_mem_nhds hw2)
    filter_upwards [hlt, e1, e2] with θ h1 h2 h3 hmem
    rw [mem_Tb_iff po h1] at hmem
    exact hmem.2 t (mem_Icc_of_le ht) ⟨h2, h3⟩
  · by_cases hy0 : 0 ≤ p 1
    · by_cases hy1 : p 1 ≤ 1
      · have : ∃ t ∈ Icc 0 (Qb (π / 2)).1,
            0 < Ab (π / 2) t (p 0) (p 1) ∨ 0 < Bb (π / 2) t (p 0) (p 1) := by
          by_contra h
          push Not at h
          exact hc ⟨hy0, hy1, h⟩
        obtain ⟨t, ht, hab⟩ := this
        have ht' : t ∈ Icc 0 (π / 2) := hI ▸ ht
        rcases hab with ha | hb
        · have e1 := (continuousAt_Ab_fixed po ht' (p 0) (p 1)).eventually (lt_mem_nhds ha)
          filter_upwards [hlt, e1] with θ h1 h2 hmem
          rw [mem_Tb_iff po h1] at hmem
          exact absurd (hmem.1.2.2 t (mem_Icc_of_le ht)).1 (not_le.mpr h2)
        · have e1 := (continuousAt_Bb_fixed po ht' (p 0) (p 1)).eventually (lt_mem_nhds hb)
          filter_upwards [hlt, e1] with θ h1 h2 hmem
          rw [mem_Tb_iff po h1] at hmem
          exact absurd (hmem.1.2.2 t (mem_Icc_of_le ht)).2 (not_le.mpr h2)
      · filter_upwards [hlt] with θ h1 hmem
        rw [mem_Tb_iff po h1] at hmem
        exact hy1 hmem.1.2.1
    · filter_upwards [hlt] with θ h1 hmem
      rw [mem_Tb_iff po h1] at hmem
      exact hy0 hmem.1.1

/-! ## A point of the limit sofa off the exceptional set is eventually inside -/

theorem eventually_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Tb (π / 2))
    (hE : p ∉ exc (π / 2) c₀.1 c₀.2.1 c₀.2.2) : ∀ᶠ θ in 𝓝 (π / 2), p ∈ Tb θ := by
  have hlt : ∀ᶠ θ in 𝓝 (π / 2), θ < θ₁ := Iio_mem_nhds po.order.1
  have hp' : p ∈ fivePhaseSofa (π / 2) c₀.1 c₀.2.1 c₀.2.2 := Tb_pi_div_two' po ▸ hp
  have hcap := ((mem_Tb_iff po po.order.1 p).mp hp).1
  let P : ℝ → ℝ → Prop := fun θ s =>
    Ab θ (s * θcl θ) (p 0) (p 1) < 0 ∧ Bb θ (s * θcl θ) (p 0) (p 1) < 0 ∧
      (-1 < Ab θ (s * θcl θ) (p 0) (p 1) ∨ -1 < Bb θ (s * θcl θ) (p 0) (p 1))
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (π / 2, s), P z.1 z.2 := by
    intro s hs
    have ht := mem_Icc_scaled hs
    obtain ⟨h1, h2, h3⟩ := strict_of_mem setup₀ fiveHeight_pi_div_two hp' hE ht
    rw [← Ab_pi_div_two po] at h1
    rw [← Bb_pi_div_two po] at h2
    rw [← Ab_pi_div_two po, ← Bb_pi_div_two po] at h3
    have c1 := (continuousAt_Ab_scaled po hs (p 0) (p 1)).eventually (gt_mem_nhds h1)
    have c2 := (continuousAt_Bb_scaled po hs (p 0) (p 1)).eventually (gt_mem_nhds h2)
    rcases h3 with h3 | h3
    · have c3 := (continuousAt_Ab_scaled po hs (p 0) (p 1)).eventually (lt_mem_nhds h3)
      filter_upwards [c1, c2, c3] with z e1 e2 e3
      exact ⟨e1, e2, Or.inl e3⟩
    · have c3 := (continuousAt_Bb_scaled po hs (p 0) (p 1)).eventually (lt_mem_nhds h3)
      filter_upwards [c1, c2, c3] with z e1 e2 e3
      exact ⟨e1, e2, Or.inr e3⟩
  have hK := isCompact_Icc.eventually_forall_of_forall_eventually hP
  filter_upwards [hK, hlt] with θ hθ h1
  rw [mem_Tb_iff po h1]
  have hpos : 0 < θcl θ := lt_of_lt_of_le (by positivity) (pi_div_two_le_θcl θ)
  have key : ∀ t ∈ Icc 0 (Qb θ).1, P θ (t / θcl θ) ∧ t / θcl θ * θcl θ = t := by
    intro t ht
    rw [Qb_fst] at ht
    refine ⟨hθ _ ⟨div_nonneg ht.1 hpos.le, (div_le_one hpos).mpr ht.2⟩, div_mul_cancel₀ _ hpos.ne'⟩
  refine ⟨⟨hcap.1, hcap.2.1, fun t ht => ?_⟩, fun t ht hw => ?_⟩
  · obtain ⟨h, e⟩ := key t ht
    simp only [P, e] at h
    exact ⟨h.1.le, h.2.1.le⟩
  · obtain ⟨h, e⟩ := key t ht
    simp only [P, e] at h
    rcases h.2.2 with h' | h'
    · exact lt_asymm h' hw.1
    · exact lt_asymm h' hw.2

end Cont

/-! ## The sofas near `π / 2` lie in a fixed box -/

/-- The box `[-R, R] × [-1, 1]`. -/
def box (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  OnePhase.toProd ⁻¹' (Icc (-R) R ×ˢ Icc (-1) 1)

theorem measurableSet_box (R : ℝ) : MeasurableSet (box R) :=
  OnePhase.toProd.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_box_ne_top (R : ℝ) : volume (box R) ≠ ⊤ := by
  rw [box, OnePhase.toProd_measurePreserving.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem mem_box {R : ℝ} {p : EuclideanSpace ℝ (Fin 2)} (h0 : |p 0| ≤ R) (h1 : |p 1| ≤ 1) :
    p ∈ box R :=
  ⟨abs_le.mp h0, abs_le.mp h1⟩

section Box

variable (po : ObtuseParameters)
include po

theorem eventually_subset_box : ∃ R, ∀ᶠ θ in 𝓝 (π / 2), Tb θ ⊆ box R := by
  have hlt : ∀ᶠ θ in 𝓝 (π / 2), θ < θ₁ := Iio_mem_nhds po.order.1
  have hs : ∀ᶠ θ in 𝓝 (π / 2), 1 / 2 < sin (θcl θ) := by
    have : ContinuousAt (fun θ => sin (θcl θ)) (π / 2) :=
      (continuous_sin.comp continuous_θcl).continuousAt
    exact this.eventually (lt_mem_nhds (by show 1 / 2 < sin (θcl (π / 2)); rw [θcl_pi_div_two, sin_pi_div_two]; norm_num))
  have h5 : |θcl (π / 2)| < 5 := by
    rw [θcl_pi_div_two, abs_lt]; constructor <;> linarith [pi_pos, pi_lt_four]
  have hQ : ContinuousAt (fun θ => (Qb θ, θcl θ)) (π / 2) :=
    (continuousAt_Qb po).prodMk continuous_θcl.continuousAt
  have hY1 : ContinuousAt (fun θ => Y1 (Qb θ).1 (armQ (Qb θ)) (θcl θ)) (π / 2) := by
    show ContinuousAt ((fun z : Par × ℝ => Y1 z.1.1 (armQ z.1) z.2) ∘
      (fun θ => (Qb θ, θcl θ))) (π / 2)
    exact (continuousAt_Y1_joint (q₀ := Qb (π / 2)) (t₀ := θcl (π / 2)) hq₀ h5).comp_of_eq hQ rfl
  have hY2 : ContinuousAt (fun θ => Y2 (Qb θ).1 (armQ (Qb θ)) (θcl θ)) (π / 2) := by
    show ContinuousAt ((fun z : Par × ℝ => Y2 z.1.1 (armQ z.1) z.2) ∘
      (fun θ => (Qb θ, θcl θ))) (π / 2)
    exact (continuousAt_Y2_joint (q₀ := Qb (π / 2)) (t₀ := θcl (π / 2)) hq₀ h5).comp_of_eq hQ rfl
  set M := |Y1 (Qb (π / 2)).1 (armQ (Qb (π / 2))) (θcl (π / 2))| +
    |Y2 (Qb (π / 2)).1 (armQ (Qb (π / 2))) (θcl (π / 2))| + 2 with hM
  have e1 := hY1.abs.eventually (Iio_mem_nhds (show
    |Y1 (Qb (π / 2)).1 (armQ (Qb (π / 2))) (θcl (π / 2))| < M by
      rw [hM]; linarith [abs_nonneg (Y2 (Qb (π / 2)).1 (armQ (Qb (π / 2))) (θcl (π / 2)))]))
  have e2 := hY2.abs.eventually (Iio_mem_nhds (show
    |Y2 (Qb (π / 2)).1 (armQ (Qb (π / 2))) (θcl (π / 2))| < M by
      rw [hM]; linarith [abs_nonneg (Y1 (Qb (π / 2)).1 (armQ (Qb (π / 2))) (θcl (π / 2)))]))
  refine ⟨4 + 2 * (2 * M + 1), ?_⟩
  filter_upwards [hlt, hs, e1, e2] with θ h1 hsin hb1 hb2 p hp
  rw [mem_Tb_iff po h1] at hp
  obtain ⟨⟨hy0, hy1, hw⟩, -⟩ := hp
  have hΘ : 0 ≤ (Qb θ).1 := le_trans (by positivity) (pi_div_two_le_θcl θ)
  have a0 := (hw 0 ⟨le_rfl, hΘ⟩).1
  have bθ := (hw (Qb θ).1 ⟨hΘ, le_rfl⟩).2
  rw [Qb_fst] at a0 bθ hb1 hb2
  set Θ := θcl θ
  set f := armQ (Qb θ)
  have hsn : sin Θ ≠ 0 := by intro h; rw [h] at hsin; norm_num at hsin
  have ha0 : aval Θ f 0 (p 0) (p 1) = p 0 * sin Θ + p 1 * cos Θ - 1 := by
    rw [aval, Y1_zero, Y2_zero, sub_zero]
    linear_combination -(tan_half_mul_sin_add_cos hsn)
  rw [ha0] at a0
  unfold bval at bθ
  have hc1 := neg_one_le_cos Θ
  have hc2 := cos_le_one Θ
  have hs1 := sin_le_one Θ
  have hyc : -1 ≤ p 1 * cos Θ := by nlinarith
  refine mem_box ?_ (abs_le.mpr ⟨by linarith, hy1⟩)
  have hY1s : -|Y1 Θ f Θ| ≤ Y1 Θ f Θ * sin Θ := by
    have : |Y1 Θ f Θ * sin Θ| ≤ |Y1 Θ f Θ| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    linarith [neg_abs_le (Y1 Θ f Θ * sin Θ)]
  have hY2c : -(1 + |Y2 Θ f Θ|) ≤ (p 1 - Y2 Θ f Θ) * cos Θ := by
    have : |(p 1 - Y2 Θ f Θ) * cos Θ| ≤ 1 + |Y2 Θ f Θ| := by
      rw [abs_mul]
      calc |p 1 - Y2 Θ f Θ| * |cos Θ| ≤ |p 1 - Y2 Θ f Θ| * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
        _ ≤ |p 1| + |Y2 Θ f Θ| := by rw [mul_one]; exact abs_sub _ _
        _ ≤ 1 + |Y2 Θ f Θ| := by rw [abs_of_nonneg hy0]; linarith
    linarith [neg_abs_le ((p 1 - Y2 Θ f Θ) * cos Θ)]
  have hlow : -(2 * M + 1) ≤ p 0 * sin Θ := by nlinarith
  have hup : p 0 * sin Θ ≤ 2 := by linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  rw [abs_le]
  constructor
  · by_contra h
    push Not at h
    have hneg : p 0 < 0 := by linarith
    have := mul_lt_mul_of_neg_left hsin hneg
    linarith
  · by_contra h
    push Not at h
    have := mul_lt_mul_of_pos_left hsin (show 0 < p 0 by linarith)
    linarith

end Box

/-! ## The limit -/

/-- **The sofas along the clamped Gerver branch converge in area** at `π / 2`. -/
theorem tendsto_volume_Tb (po : ObtuseParameters) :
    Tendsto (fun θ => volume (Tb θ)) (𝓝 (π / 2)) (𝓝 (volume (Tb (π / 2)))) := by
  obtain ⟨R, hR⟩ := eventually_subset_box po
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 (π / 2))
    (isClosed_sofaOfArm _ _).measurableSet (fun θ => (isClosed_sofaOfArm _ _).measurableSet)
    (measurableSet_box R) (volume_box_ne_top R) hR ?_
  have hnull := measure_eq_zero_iff_ae_notMem.mp (volume_exc setup₀)
  filter_upwards [hnull] with p hE
  by_cases hp : p ∈ Tb (π / 2)
  · filter_upwards [eventually_mem po hp hE] with θ h
    exact iff_of_true h hp
  · filter_upwards [eventually_not_mem po hp] with θ h
    exact iff_of_false h hp

/-- **The right limit of the obtuse five-phase area at `π / 2`**: `|G_θ| → μ(π / 2)` as
`θ ↓ π / 2`.  This is the input `hG5` of `fullStatement_of_remaining`. -/
theorem tendsto_volume_Gobtuse (po : ObtuseParameters) :
    Tendsto (fun θ => volume (Gobtuse θ)) (𝓝[>] (π / 2)) (𝓝 (sofaConstant (π / 2))) := by
  rw [RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa, ← Tb_pi_div_two po]
  refine ((tendsto_volume_Tb po).mono_left nhdsWithin_le_nhds).congr' ?_
  have hlt : ∀ᶠ θ in 𝓝[>] (π / 2), θ < θ₁ :=
    nhdsWithin_le_nhds (Iio_mem_nhds po.order.1)
  filter_upwards [hlt, self_mem_nhdsWithin] with θ h1 h0
  rw [Gobtuse_eq po h0 h1]

end AngledSofa.ObtuseMono
