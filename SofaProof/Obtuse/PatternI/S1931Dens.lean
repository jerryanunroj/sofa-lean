import SofaProof.Obtuse.PatternI.S1931Cap
import SofaProof.Acute.FiveTails

/-!
# The surface area measure of `K* = K_S` and Proposition 19.3.2 (Section 19.3.1)

Let `S = sofaOfArm θ f` with `ArmFacts θ f`, and `K = capOf θ S`. Suppose that the contact
curve `c_β` of the construction moves with velocity `ρ v_β` (off a countable set), with a
nonnegative locally integrable `ρ` (`BetaDensity`). By the reflection `σ` the contact curve
`c_α` then moves with velocity `ρ(θ − t) v_α`. Since the faces of `K` in the directions
`α(t)`, `β(t)` are the contact points (`S1931Cap.lean`), the arc-length function of `K` has
derivative `ρ(θ − t)` along `α` and `ρ(t)` along `β`. So:

* `sigma_al`, `sigma_be`: `σ_K = ρ_α dψ` on `α((0, θ))` and `σ_K = ρ_β dψ` on `β((0, θ))`;
* `regular`: `K` is a regular cap (Section 19.1);
* `rhoAl_ae`, `rhoBe_ae`: a.e. on `[0, θ]`, `ρ_α(t) = ρ(θ − t)` and `ρ_β(t) = ρ(t)`.

With the balance law of the datum (Definition 13.3.1, (13.3)),
`ρ = F 1_I + (1 − ρ) 1_{[0, ψ]}`, this gives **Proposition 19.3.2** in the form `Prop1932`
(`prop1932_of_density`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.FiveSofa (aval bval InCap InWedge Y1 Y2 Q1 Q2 Ca1 Ca2 Cb1 Cb2 Mid Fa Ga)
open scoped RealInnerProductSpace ENNReal

/-- The density data of the `β`-contact curve: `c_β' = ρ v_β` on `(0, θ) ∖ B`, with `ρ ≥ 0`
on `[0, θ]`, measurable and locally integrable. -/
structure BetaDensity (θ : ℝ) (f ρ : ℝ → ℝ) (B : Set ℝ) : Prop where
  arm : ArmFacts θ f
  countable : B.Countable
  meas : Measurable ρ
  integ : ∀ a b, IntervalIntegrable ρ volume a b
  nonneg : ∀ t ∈ Icc 0 θ, 0 ≤ ρ t
  d1 : ∀ t ∈ Ioo 0 θ, t ∉ B → HasDerivAt (Cb1 θ f) (-(ρ t * cos t)) t
  d2 : ∀ t ∈ Ioo 0 θ, t ∉ B → HasDerivAt (Cb2 θ f) (-(ρ t * sin t)) t

/-- A measure on `ℝ` whose restriction to a measurable set `s` has density `g` has
Radon–Nikodym derivative `g` almost everywhere on `s`. -/
theorem rnDeriv_ae_of_restrict (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {s : Set ℝ}
    (hs : MeasurableSet s) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (h : μ.restrict s = (volume.restrict s).withDensity g) :
    ∀ᵐ ψ ∂volume, ψ ∈ s → μ.rnDeriv volume ψ = g ψ := by
  have h1 := Measure.rnDeriv_restrict μ volume hs
  rw [h, ← withDensity_indicator hs] at h1
  have h2 := Measure.rnDeriv_withDensity volume (hg.indicator hs)
  filter_upwards [h1, h2] with ψ e1 e2 hψ
  rw [e1, indicator_of_mem hψ] at e2
  rw [e2, indicator_of_mem hψ]

namespace BetaDensity

variable {θ : ℝ} {f ρ : ℝ → ℝ} {B : Set ℝ} (D : BetaDensity θ f ρ B)
include D

set_option linter.unusedSectionVars false

local notation "𝒦" => capOf θ (sofaOfArm θ f)

theorem hasDerivAt_Ca1 {t : ℝ} (ht : θ - t ∈ Ioo 0 θ) (hB : θ - t ∉ B) :
    HasDerivAt (Ca1 θ f) (-(ρ (θ - t) * cos (θ - t))) t := by
  have e : Ca1 θ f = fun s => Mid θ f - Cb1 θ f (θ - s) := by
    funext s; rw [FiveSofa.Cb1_eq D.arm.cont, sub_sub_cancel, sub_sub_cancel]
  rw [e]
  refine ((D.d1 _ ht hB).comp_const_sub θ t).const_sub (Mid θ f) |>.congr_deriv ?_
  ring

theorem hasDerivAt_Ca2 {t : ℝ} (ht : θ - t ∈ Ioo 0 θ) (hB : θ - t ∉ B) :
    HasDerivAt (Ca2 θ f) (ρ (θ - t) * sin (θ - t)) t := by
  have e : Ca2 θ f = fun s => Cb2 θ f (θ - s) := by
    funext s; rw [FiveSofa.Cb2_eq D.arm.cont, sub_sub_cancel]
  rw [e]
  refine ((D.d2 _ ht hB).comp_const_sub θ t).congr_deriv ?_
  ring

theorem countable_refl : ((fun t => θ - t) ⁻¹' B).Countable :=
  D.countable.preimage (sub_right_injective)

/-- `σ_K(β((a, b])) = ∫_a^b ρ` for `0 < a ≤ b ≤ θ`. -/
theorem arcFn_be_sub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ θ) :
    arcFn 𝒦 (be b) - arcFn 𝒦 (be a) = ∫ t in a..b, ρ t := by
  have A := D.arm
  have hh := continuous_supportFn A.isCompact_K A.nonempty_K
  set G : ℝ → ℝ := fun t => -(Cb1 θ f t * cos t) - Cb2 θ f t * sin t with hGdef
  set H : ℝ → ℝ := fun t => -(Cb1 θ f t * sin t) + Cb2 θ f t * cos t with hHdef
  have hG : ∀ t ∈ Ioc 0 θ, ⟪vtxP 𝒦 (be t), v (be t)⟫ = G t := fun t ht => by
    rw [A.vtxP_be ht, inner_eq, v_be_zero, v_be_one, mk_zero, mk_one]; simp only [hGdef]; ring
  have hH : ∀ t ∈ Icc 0 θ, supportFn 𝒦 (be t) = H t := fun t ht => by
    have h := bval_eq_inner (θ := θ) (f := f) t !₂[Cb1 θ f t, Cb2 θ f t]
    rw [mk_zero, mk_one, FiveSofa.bval_Cb_self, inner_u_be, mk_zero, mk_one] at h
    rw [A.supportFn_K_be ht]; simp only [hHdef]; linarith
  have hc1 := FiveSofa.continuous_Cb1 (θ := θ) A.cont
  have hc2 := FiveSofa.continuous_Cb2 (θ := θ) A.cont
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∈ Ioo a b \ B, HasDerivAt G (ρ t - H t) t := fun t ht => by
    have hI : t ∈ Ioo 0 θ := ⟨ha.trans ht.1.1, ht.1.2.trans_le hb⟩
    refine (((D.d1 t hI ht.2).mul (hasDerivAt_cos t)).neg.sub
      ((D.d2 t hI ht.2).mul (hasDerivAt_sin t))).congr_deriv ?_
    simp only [hHdef]
    linear_combination ρ t * sin_sq_add_cos_sq t
  have hρi : IntervalIntegrable ρ volume a b := D.integ a b
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le G (fun t => ρ t - H t) hab
    D.countable hGc.continuousOn hGd (hρi.sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub hρi (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in be a..be b, supportFn 𝒦 s = ∫ t in a..b, H t := by
    rw [show be a = a + π / 2 from rfl, show be b = b + π / 2 from rfl,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact hH t ⟨ha.le.trans ht.1, ht.2.trans hb⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (be b)) (hh.intervalIntegrable (μ := volume) 0 (be a))
  unfold arcFn
  rw [hG b ⟨ha.trans_le hab, hb⟩, hG a ⟨ha, hab.trans hb⟩]
  linarith

/-- `σ_K(α((a, b])) = ∫_a^b ρ(θ − t)` for `0 ≤ a ≤ b < θ`. -/
theorem arcFn_al_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < θ) :
    arcFn 𝒦 (al θ b) - arcFn 𝒦 (al θ a) = ∫ t in a..b, ρ (θ - t) := by
  have A := D.arm
  have hh := continuous_supportFn A.isCompact_K A.nonempty_K
  set G : ℝ → ℝ := fun t => -(Ca1 θ f t * cos (θ - t)) + Ca2 θ f t * sin (θ - t) with hGdef
  set H : ℝ → ℝ := fun t => Ca1 θ f t * sin (θ - t) + Ca2 θ f t * cos (θ - t) with hHdef
  have hG : ∀ t ∈ Ico 0 θ, ⟪vtxP 𝒦 (al θ t), v (al θ t)⟫ = G t := fun t ht => by
    rw [A.vtxP_al ht, inner_eq, v_al_zero, v_al_one, mk_zero, mk_one]; simp only [hGdef]; ring
  have hH : ∀ t ∈ Icc 0 θ, supportFn 𝒦 (al θ t) = H t := fun t ht => by
    have h := aval_eq_inner (θ := θ) (f := f) t !₂[Ca1 θ f t, Ca2 θ f t]
    rw [mk_zero, mk_one, FiveSofa.aval_Ca_self, inner_u_al, mk_zero, mk_one] at h
    rw [A.supportFn_K_al ht]; simp only [hHdef]; linarith
  have hc1 := FiveSofa.continuous_Ca1 (θ := θ) A.cont
  have hc2 := FiveSofa.continuous_Ca2 (θ := θ) A.cont
  have hGc : Continuous G := by simp only [hGdef]; fun_prop
  have hHc : Continuous H := by simp only [hHdef]; fun_prop
  have hGd : ∀ t ∈ Ioo a b \ ((fun t => θ - t) ⁻¹' B),
      HasDerivAt G (ρ (θ - t) - H t) t := fun t ht => by
    have hI : θ - t ∈ Ioo 0 θ := ⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩
    have hsn : HasDerivAt (fun s => sin (θ - s)) (cos (θ - t) * (-1)) t :=
      ((hasDerivAt_id t).const_sub θ).sin
    have hcs : HasDerivAt (fun s => cos (θ - s)) (-sin (θ - t) * (-1)) t :=
      ((hasDerivAt_id t).const_sub θ).cos
    refine (((D.hasDerivAt_Ca1 hI ht.2).mul hcs).neg.add
      ((D.hasDerivAt_Ca2 hI ht.2).mul hsn)).congr_deriv ?_
    simp only [hHdef]
    linear_combination ρ (θ - t) * sin_sq_add_cos_sq (θ - t)
  have hρi : IntervalIntegrable (fun t => ρ (θ - t)) volume a b := by
    have := (D.integ (θ - b) (θ - a)).comp_sub_left θ
    simpa only [sub_sub_cancel] using this.symm
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le G (fun t => ρ (θ - t) - H t) hab
    D.countable_refl hGc.continuousOn hGd (hρi.sub (hHc.intervalIntegrable a b))
  rw [intervalIntegral.integral_sub hρi (hHc.intervalIntegrable a b)] at hFTC
  have hint : ∫ s in al θ a..al θ b, supportFn 𝒦 s = ∫ t in a..b, H t := by
    rw [show al θ a = a + (π / 2 - θ) from rfl, show al θ b = b + (π / 2 - θ) from rfl,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    exact hH t ⟨ha.trans ht.1, ht.2.trans hb.le⟩
  have hsub := intervalIntegral.integral_interval_sub_left
    (hh.intervalIntegrable (μ := volume) 0 (al θ b))
    (hh.intervalIntegrable (μ := volume) 0 (al θ a))
  unfold arcFn
  rw [hG b ⟨ha.trans hab, hb⟩, hG a ⟨ha, hab.trans_lt hb⟩]
  linarith

/-- The angular density on the `β`-side, `ψ ↦ ρ(ψ − π/2)`. -/
theorem integrableOn_shift (c : ℝ) (a b : ℝ) : IntegrableOn (fun ψ => ρ (ψ - c)) (Ioc a b) := by
  have := ((D.integ (a - c) (b - c)).comp_sub_right c)
  simp only [sub_add_cancel] at this
  exact this.def'.mono_set Ioc_subset_uIoc

theorem integrableOn_shift' (c : ℝ) (a b : ℝ) :
    IntegrableOn (fun ψ => ρ (c - ψ)) (Ioc a b) := by
  have := ((D.integ (c - b) (c - a)).comp_sub_left c)
  simp only [sub_sub_cancel] at this
  exact this.symm.def'.mono_set Ioc_subset_uIoc

/-- **`σ_K = ρ_β dψ` on `β((0, θ))`.** -/
theorem sigma_be :
    (sigmaK 𝒦).restrict (Ioo (π / 2) (π / 2 + θ)) =
      (volume.restrict (Ioo (π / 2) (π / 2 + θ))).withDensity
        (fun ψ => ENNReal.ofReal (ρ (ψ - π / 2))) := by
  have A := D.arm
  refine restrict_Ioo_eq_withDensity_of_Ioc (D.meas.comp (measurable_sub_const _))
    (D.integrableOn_shift _) (fun ψ hψ => D.nonneg _ ⟨by linarith [hψ.1], by linarith [hψ.2]⟩)
    fun a b ha hab hb => ?_
  rw [sigmaK_Ioc A.isCompact_K A.nonempty_K]
  congr 1
  have h := D.arcFn_be_sub (a := a - π / 2) (b := b - π / 2) (by linarith) (by linarith)
    (by linarith)
  simp only [be, sub_add_cancel] at h
  rw [h, intervalIntegral.integral_comp_sub_right (fun ψ => ρ ψ) (π / 2)]

/-- **`σ_K = ρ_α dψ` on `α((0, θ))`.** -/
theorem sigma_al :
    (sigmaK 𝒦).restrict (Ioo (π / 2 - θ) (π / 2)) =
      (volume.restrict (Ioo (π / 2 - θ) (π / 2))).withDensity
        (fun ψ => ENNReal.ofReal (ρ (π / 2 - ψ))) := by
  have A := D.arm
  refine restrict_Ioo_eq_withDensity_of_Ioc (D.meas.comp (measurable_const.sub measurable_id))
    (D.integrableOn_shift' _) (fun ψ hψ => D.nonneg _ ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
    fun a b ha hab hb => ?_
  rw [sigmaK_Ioc A.isCompact_K A.nonempty_K]
  congr 1
  have h := D.arcFn_al_sub (a := a - (π / 2 - θ)) (b := b - (π / 2 - θ)) (by linarith)
    (by linarith) (by linarith)
  simp only [al, sub_add_cancel] at h
  rw [h, ← intervalIntegral.integral_comp_sub_right (fun t => ρ (θ - t)) (π / 2 - θ)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  show ρ (θ - (t - (π / 2 - θ))) = ρ (π / 2 - t)
  congr 1; ring

/-- **`K` is a regular cap** (Section 19.1): grounded, and `σ_K` is absolutely continuous on
`J ∖ {π/2}` (no atoms at the ends `α(0)`, `β(θ)`). -/
theorem regular : IsRegularCapI θ 𝒦 := by
  have A := D.arm
  refine ⟨A.isCap, A.grounded, fun N hN => ?_⟩
  have hJ : MeasurableSet (Jθ θ \ {π / 2}) := measurableSet_Icc.diff (measurableSet_singleton _)
  rw [Measure.restrict_apply' hJ]
  have hac : ∀ {c d : ℝ} {g : ℝ → ℝ≥0∞},
      (sigmaK 𝒦).restrict (Ioo c d) = (volume.restrict (Ioo c d)).withDensity g →
      sigmaK 𝒦 (N ∩ Ioo c d) = 0 := by
    intro c d g h
    rw [← Measure.restrict_apply' measurableSet_Ioo, h]
    exact (withDensity_absolutelyContinuous _ _)
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hN)
  have h1 := hac D.sigma_al
  have h2 := hac D.sigma_be
  have h3 : sigmaK 𝒦 {π / 2 - θ} = 0 := by
    rw [sigmaK_singleton A.isCompact_K A.nonempty_K,
      show π / 2 - θ = al θ 0 by simp [al], A.edgeLength_al ⟨le_rfl, A.pos⟩, ENNReal.ofReal_zero]
  have h4 : sigmaK 𝒦 {π / 2 + θ} = 0 := by
    rw [sigmaK_singleton A.isCompact_K A.nonempty_K,
      show π / 2 + θ = be θ by simp [be]; ring, A.edgeLength_be ⟨A.pos, le_rfl⟩,
      ENNReal.ofReal_zero]
  refine measure_mono_null ?_ (measure_union_null (measure_union_null (measure_union_null h1 h2)
    h3) h4)
  rintro ψ ⟨hψN, ⟨hψ1, hψ2⟩, hψ3⟩
  simp only [mem_singleton_iff] at hψ3
  simp only [mem_union, mem_inter_iff, mem_Ioo, mem_singleton_iff]
  rcases hψ1.lt_or_eq with h | h
  · rcases hψ2.lt_or_eq with h' | h'
    · rcases lt_or_gt_of_ne hψ3 with h'' | h''
      · exact Or.inl (Or.inl (Or.inl ⟨hψN, h, h''⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hψN, h'', h'⟩))
    · exact Or.inr h'
  · exact Or.inl (Or.inr h.symm)

theorem rnDeriv_be_ae :
    ∀ᵐ ψ ∂volume, ψ ∈ Ioo (π / 2) (π / 2 + θ) →
      (sigmaK 𝒦).rnDeriv volume ψ = ENNReal.ofReal (ρ (ψ - π / 2)) :=
  rnDeriv_ae_of_restrict _ measurableSet_Ioo
    (ENNReal.measurable_ofReal.comp (D.meas.comp (measurable_sub_const _))) D.sigma_be

theorem rnDeriv_al_ae :
    ∀ᵐ ψ ∂volume, ψ ∈ Ioo (π / 2 - θ) (π / 2) →
      (sigmaK 𝒦).rnDeriv volume ψ = ENNReal.ofReal (ρ (π / 2 - ψ)) :=
  rnDeriv_ae_of_restrict _ measurableSet_Ioo
    (ENNReal.measurable_ofReal.comp (D.meas.comp (measurable_const.sub measurable_id)))
    D.sigma_al

/-- `ρ_β = ρ` a.e. on `[0, θ]`. -/
theorem rhoBe_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoBe 𝒦 t = ρ t := by
  have h := (measurePreserving_add_right volume (π / 2)).quasiMeasurePreserving.ae D.rnDeriv_be_ae
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, (countable_singleton (0 : ℝ)).ae_notMem volume,
    (countable_singleton θ).ae_notMem volume] with t ht h0 hθ htI
  simp only [mem_singleton_iff] at h0 hθ
  have hm : t + π / 2 ∈ Ioo (π / 2) (π / 2 + θ) :=
    ⟨by linarith [lt_of_le_of_ne htI.1 (Ne.symm h0)], by linarith [lt_of_le_of_ne htI.2 hθ]⟩
  rw [rhoBe, be, ht hm, add_sub_cancel_right, ENNReal.toReal_ofReal (D.nonneg t htI)]

/-- `ρ_α(t) = ρ(θ − t)` a.e. on `[0, θ]`. -/
theorem rhoAl_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoAl θ 𝒦 t = ρ (θ - t) := by
  have h := (measurePreserving_add_right volume (π / 2 - θ)).quasiMeasurePreserving.ae
    D.rnDeriv_al_ae
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, (countable_singleton (0 : ℝ)).ae_notMem volume,
    (countable_singleton θ).ae_notMem volume] with t ht h0 hθ htI
  simp only [mem_singleton_iff] at h0 hθ
  have hm : t + (π / 2 - θ) ∈ Ioo (π / 2 - θ) (π / 2) :=
    ⟨by linarith [lt_of_le_of_ne htI.1 (Ne.symm h0)], by linarith [lt_of_le_of_ne htI.2 hθ]⟩
  have htI' : θ - t ∈ Icc 0 θ := ⟨by linarith [htI.2], by linarith [htI.1]⟩
  rw [rhoAl, al, ht hm, show π / 2 - (t + (π / 2 - θ)) = θ - t by ring,
    ENNReal.toReal_ofReal (D.nonneg _ htI')]

/-- `ρ_β(θ − t) = ρ(θ − t)` a.e. on `[0, θ]`. -/
theorem rhoBe_refl_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), rhoBe 𝒦 (θ - t) = ρ (θ - t) := by
  have h := D.rhoBe_ae
  rw [ae_restrict_iff' measurableSet_Icc] at h ⊢
  have h' := (Measure.measurePreserving_sub_left volume θ).quasiMeasurePreserving.ae h
  filter_upwards [h'] with t ht htI
  exact ht ⟨by linarith [htI.2], by linarith [htI.1]⟩

theorem ae_notMem_refl : ∀ᵐ t ∂(volume.restrict (Icc 0 θ)), θ - t ∉ B :=
  ae_restrict_of_ae (D.countable_refl.ae_notMem volume)

end BetaDensity

/-- **Proposition 19.3.2** (`Prop1932 θ ψ`) for `G_θ = sofaOfArm θ f`, from the density data of
the contact curve and the balance law `ρ = F 1_{I_G} + (1 − ρ) 1_{[0, ψ]}` of the datum
(Definition 13.3.1, (13.3)), off a countable set. -/
theorem prop1932_of_density {θ ψ : ℝ} {f ρ : ℝ → ℝ} {B : Set ℝ} (D : BetaDensity θ f ρ B)
    (hG : Gobtuse θ = sofaOfArm θ f) (h0 : 0 < phiG θ) (h1 : phiG θ < θ / 2)
    (h2 : phiG θ ≤ ψ) (h3 : ψ ≤ θ - phiG θ)
    (bal : ∀ x ∈ Icc 0 θ, x ∉ B → ρ x =
      (if x ∈ Icc (phiG θ) (θ - phiG θ) then Fa θ f x else 0) +
        (if x ∈ Icc 0 ψ then 1 - ρ x else 0)) :
    Prop1932 θ ψ := by
  have A := D.arm
  have hK : Kstar θ = capOf θ (sofaOfArm θ f) := by rw [Kstar, hG]
  set φ := phiG θ
  refine ⟨h0, h1, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hK]
  · exact D.regular
  · exact A.reflect
  · filter_upwards [D.rhoAl_ae, D.rhoBe_refl_ae] with t e1 e2
    rw [e1, e2]
  · exact fun t ht => A.symm_arm ht
  · filter_upwards [D.rhoAl_ae, ae_restrict_mem measurableSet_Icc, D.ae_notMem_refl] with
      t e ht hB
    have ht' : θ - t ∈ Icc 0 θ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hb := bal (θ - t) ht' hB
    have i1 : θ - t ∈ Icc φ (θ - φ) ↔ t ∈ Icc φ (θ - φ) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    have i2 : θ - t ∈ Icc 0 ψ ↔ t ∈ Icc (θ - ψ) θ := by
      simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    simp only [i1, i2] at hb
    rw [e, A.armG_eq_Ga ht, FiveSofa.Ga_eq]
    exact hb
  · filter_upwards [D.rhoBe_ae, ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (D.countable.ae_notMem volume)] with t e ht hB
    rw [e, A.armF_eq_Fa ht]
    exact bal t ht hB
  · rw [A.areaI_K, Gval, hG, ENNReal.ofReal_toReal A.isCompact.measure_lt_top.ne]

end AngledSofa.Obtuse.PatternI
