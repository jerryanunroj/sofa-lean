import SofaProof.OnePhase.Slices

/-!
# The area of the one-phase sofa

For `0 < θ ≤ φ*` we prove `|S_θ| = A₁(θ)` (Theorem 8.1.3).  The computation does not use
Green's theorem.  By Cavalieri's principle,

* the cap `K` has area `∫₀¹ (c_α₁(σ_α(y)) - c_β₁(σ_β(y))) dy`, which after the substitutions
  `y = c_α₂(t)` and `y = c_β₂(t)` becomes `∫₀^θ (c_α₁ c_α₂' + c_β₁ c_β₂') dt`;
* the region `K \ S_θ` below the corner path has area `∫_{2m}^0 q₂(σ_q(x)) dx`, which after
  the substitution `x = q₁(t)` becomes `-∫₀^θ q₂ q₁' dt`.

The integrand `c_α₁ c_α₂' + c_β₁ c_β₂' + q₂ q₁'` has the explicit antiderivative
`P / 2 + (Φ(t) - Φ(θ - t)) / (2 sin θ)`, where `P = c_α₁ c_α₂ + c_β₁ c_β₂ + q₁ q₂` and
`Φ' = f - tan(θ/2)` is the arm length.  This uses the contact identities (Proposition 8.4.1
and eq. (8.11)): `c_α` lies on the `α`-wall at time `t`, `c_β` on the `β`-wall, and `q` at
distance one from both.
-/

noncomputable section

namespace AngledSofa

namespace OnePhase

open Real Set MeasureTheory

/-! ### Cavalieri's principle in the plane -/

/-- The identification of the Euclidean plane with `ℝ × ℝ`. -/
def toProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem toProd_measurePreserving : MeasurePreserving toProd :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- Cavalieri's principle with vertical slices. -/
theorem volume_eq_lintegral_vert {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    volume A = ∫⁻ x, volume {y : ℝ | !₂[x, y] ∈ A} := by
  rw [← toProd_measurePreserving.symm.measure_preimage_equiv A, Measure.volume_eq_prod,
    Measure.prod_apply (toProd.symm.measurable hA)]
  rfl

/-- Cavalieri's principle with horizontal slices. -/
theorem volume_eq_lintegral_horiz {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    volume A = ∫⁻ y, volume {x : ℝ | !₂[x, y] ∈ A} := by
  rw [← toProd_measurePreserving.symm.measure_preimage_equiv A, Measure.volume_eq_prod,
    Measure.prod_apply_symm (toProd.symm.measurable hA)]
  rfl

/-- The substitution `y = f(u)` for an injective differentiable `f` on `[a, b]`, applied to a
function of the inverse `u = f⁻¹(y)`. -/
theorem integral_image_invFunOn {f f' g : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hinj : InjOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) (hf' : Continuous f') :
    IntegrableOn (fun y => g (Function.invFunOn f (Icc a b) y)) (f '' Icc a b) ∧
      ∫ y in f '' Icc a b, g (Function.invFunOn f (Icc a b) y) =
        ∫ u in Icc a b, |f' u| * g u := by
  have hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x :=
    fun x _ => (hf x).hasDerivWithinAt
  have hcongr : EqOn (fun u => |f' u| • g (Function.invFunOn f (Icc a b) (f u)))
      (fun u => |f' u| * g u) (Icc a b) := by
    intro u hu
    simp only [smul_eq_mul, hinj.leftInvOn_invFunOn hu]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hd hinj]
    exact IntegrableOn.congr_fun ((hf'.abs.continuousOn).mul hg).integrableOn_Icc
      hcongr.symm measurableSet_Icc
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hd hinj]
    exact setIntegral_congr_fun measurableSet_Icc hcongr

section

variable {θ : ℝ}

theorem isClosed_cap (θ : ℝ) : IsClosed (cap θ) := by
  have : cap θ = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1} ∩ {p | p 1 ≤ 1} ∩
      ⋂ t ∈ Icc 0 θ, ({p | aval θ t (p 0) (p 1) ≤ 0} ∩ {p | bval θ t (p 0) (p 1) ≤ 0}) := by
    ext p; simp [cap, InCap, and_assoc]
  rw [this]
  refine ((isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)).inter
    (isClosed_biInter fun t _ => (isClosed_le ?_ continuous_const).inter
      (isClosed_le ?_ continuous_const))
  · unfold aval; fun_prop
  · unfold bval; fun_prop

theorem continuous_Ca1 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (Ca1 θ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Ca1 hs hc t).continuousAt

theorem continuous_Cb1 (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) : Continuous (Cb1 θ) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_Cb1 hs hc t).continuousAt

/-! ### The area of the cap -/

theorem Lk_le_Rk (h0 : 0 < θ) (h1 : θ < π / 2) {y : ℝ} (hy : y ∈ Ico 0 1) :
    Lk θ y ≤ Rk θ y := by
  obtain ⟨ha, ea⟩ := σa_spec h0 h1 (Ico_subset_Icc_self hy)
  have := inCap_Ca h0 h1 ha
  rw [ea, inCap_iff_of_lt_one h0 h1 hy] at this
  exact this.1

theorem integral_Rk (h0 : 0 < θ) (h1 : θ < π / 2) :
    IntegrableOn (Rk θ) (Icc 0 1) ∧
      ∫ y in Icc 0 1, Rk θ y = ∫ u in Icc 0 θ, |G θ u * sin (θ - u) / sin θ| * Ca1 θ u := by
  have hs := (sin_pos_of_acute h0 h1).ne'
  have hc := (cos_pos_of_acute h0 h1).ne'
  rw [← image_Ca2 h0 h1]
  have := continuous_G θ
  exact integral_image_invFunOn (hasDerivAt_Ca2 hs hc) (Ca2_strictMonoOn h0 h1).injOn
    (continuous_Ca1 hs hc).continuousOn (by fun_prop)

theorem integral_Lk (h0 : 0 < θ) (h1 : θ < π / 2) :
    IntegrableOn (Lk θ) (Icc 0 1) ∧
      ∫ y in Icc 0 1, Lk θ y = ∫ u in Icc 0 θ, |-(F θ u * sin u) / sin θ| * Cb1 θ u := by
  have hs := (sin_pos_of_acute h0 h1).ne'
  have hc := (cos_pos_of_acute h0 h1).ne'
  rw [← image_Cb2 h0 h1]
  have := continuous_F θ
  exact integral_image_invFunOn (hasDerivAt_Cb2 hs hc) (Cb2_strictAntiOn h0 h1).injOn
    (continuous_Cb1 hs hc).continuousOn (by fun_prop)

theorem volume_cap (h0 : 0 < θ) (h1 : θ < π / 2) :
    volume (cap θ) = ENNReal.ofReal (∫ y in Icc 0 1, (Rk θ y - Lk θ y)) := by
  obtain ⟨hR, -⟩ := integral_Rk h0 h1
  obtain ⟨hL, -⟩ := integral_Lk h0 h1
  rw [volume_eq_lintegral_horiz (isClosed_cap θ).measurableSet]
  have hae : (fun y => volume {x : ℝ | !₂[x, y] ∈ cap θ}) =ᵐ[volume]
      (Ico 0 1).indicator (fun y => ENNReal.ofReal (Rk θ y - Lk θ y)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1
    simp only [mem_compl_iff, mem_singleton_iff] at hy1
    have hmem : ∀ x : ℝ, (!₂[x, y] ∈ cap θ ↔ InCap θ x y) := fun x => by simp [cap]
    by_cases hy : y ∈ Ico 0 1
    · rw [indicator_of_mem hy]
      have : {x : ℝ | !₂[x, y] ∈ cap θ} = Icc (Lk θ y) (Rk θ y) := by
        ext x; rw [mem_ofPred_eq, hmem, inCap_iff_of_lt_one h0 h1 hy]
      rw [this, Real.volume_Icc]
    · rw [indicator_of_notMem hy]
      have : {x : ℝ | !₂[x, y] ∈ cap θ} = ∅ := by
        ext x
        simp only [hmem, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hy0, hy1', -⟩
        exact hy ⟨hy0, lt_of_le_of_ne hy1' hy1⟩
      rw [this, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ico,
    ← ofReal_integral_eq_lintegral_ofReal (f := fun y => Rk θ y - Lk θ y) ((hR.sub hL).mono_set Ico_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ico).mpr
        (Filter.Eventually.of_forall fun y hy => sub_nonneg.mpr (Lk_le_Rk h0 h1 hy))),
    integral_Icc_eq_integral_Ico]

/-! ### The area of the region below the corner path -/

theorem integral_Yq (h0 : 0 < θ) (h1 : θ < π / 2) :
    IntegrableOn (Yq θ) (Icc (2 * m θ) 0) ∧
      ∫ x in Icc (2 * m θ) 0, Yq θ x =
        ∫ u in Icc 0 θ, |-(G θ u * cos (θ - u) + F θ u * cos u) / sin θ| * Q2 θ u := by
  have hs := (sin_pos_of_acute h0 h1).ne'
  have hc := (cos_pos_of_acute h0 h1).ne'
  rw [← image_Q1 h0 h1]
  exact integral_image_invFunOn (hasDerivAt_Q1 hs hc) (Q1_strictAntiOn h0 h1).injOn
    (continuous_Q2 hs hc).continuousOn (by have := continuous_F θ; have := continuous_G θ; fun_prop)

theorem measurableSet_niche (θ : ℝ) : MeasurableSet (cap θ \ onePhaseSofa θ) :=
  (isClosed_cap θ).measurableSet.diff (isClosed_sofaOfArm _ _).measurableSet

theorem volume_niche (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    volume (cap θ \ onePhaseSofa θ) = ENNReal.ofReal (∫ x in Icc (2 * m θ) 0, Yq θ x) := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hs := (sin_pos_of_acute h0 h1).ne'
  have hc := (cos_pos_of_acute h0 h1).ne'
  obtain ⟨hY, -⟩ := integral_Yq h0 h1
  rw [volume_eq_lintegral_vert (measurableSet_niche θ)]
  have hslice : ∀ x, volume {y : ℝ | !₂[x, y] ∈ cap θ \ onePhaseSofa θ} =
      (Icc (2 * m θ) 0).indicator (fun x => ENNReal.ofReal (Yq θ x)) x := by
    intro x
    have hmem : ∀ y : ℝ, (!₂[x, y] ∈ cap θ \ onePhaseSofa θ ↔
        x ∈ Icc (2 * m θ) 0 ∧ y ∈ Ico 0 (Yq θ x)) := fun y => by
      rw [mem_sdiff, mem_onePhaseSofa_iff h0 hs hc, ← mem_cap_diff_iff h0 hφ]
      simp [cap]
    by_cases hx : x ∈ Icc (2 * m θ) 0
    · rw [indicator_of_mem hx]
      have : {y : ℝ | !₂[x, y] ∈ cap θ \ onePhaseSofa θ} = Ico 0 (Yq θ x) := by
        ext y; rw [mem_ofPred_eq, hmem]; exact and_iff_right hx
      rw [this, Real.volume_Ico, sub_zero]
    · rw [indicator_of_notMem hx]
      have : {y : ℝ | !₂[x, y] ∈ cap θ \ onePhaseSofa θ} = ∅ := by
        ext y; rw [mem_ofPred_eq, hmem]; simp [hx]
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hY
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun x hx => Q2_nonneg h0 h1 (σq_spec h0 h1 hx).1))]

theorem integral_Yq_nonneg (h0 : 0 < θ) (h1 : θ < π / 2) :
    0 ≤ ∫ x in Icc (2 * m θ) 0, Yq θ x :=
  setIntegral_nonneg measurableSet_Icc fun _ hx => Q2_nonneg h0 h1 (σq_spec h0 h1 hx).1

/-! ### The integral identity -/

/-- An antiderivative of the arm length `f - tan(θ/2)`. -/
def Fanti (θ t : ℝ) : ℝ :=
  (exp (cos θ / sin θ * t) / (cos θ / sin θ) - sin θ ^ 2 * t) / (sin θ * cos θ)

theorem hasDerivAt_Fanti (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Fanti θ) (F θ t) t := by
  have hk : cos θ / sin θ ≠ 0 := div_ne_zero hc hs
  have h := ((((hasDerivAt_id t).const_mul (cos θ / sin θ)).exp.div_const (cos θ / sin θ)).sub
    ((hasDerivAt_id t).const_mul (sin θ ^ 2))).div_const (sin θ * cos θ)
  refine h.congr_deriv ?_
  simp only [F, id, mul_one]
  field_simp

/-- The antiderivative of the area integrand. -/
def Ψ (θ t : ℝ) : ℝ :=
  (Ca1 θ t * Ca2 θ t + Cb1 θ t * Cb2 θ t + Q1 θ t * Q2 θ t) / 2 +
    (Fanti θ t - Fanti θ (θ - t)) / (2 * sin θ)

/-- The area integrand `c_α₁ c_α₂' + c_β₁ c_β₂' + q₂ q₁'`. -/
def integrand (θ t : ℝ) : ℝ :=
  G θ t * sin (θ - t) / sin θ * Ca1 θ t - F θ t * sin t / sin θ * Cb1 θ t -
    (G θ t * cos (θ - t) + F θ t * cos t) / sin θ * Q2 θ t

theorem hasDerivAt_Ψ (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    HasDerivAt (Ψ θ) (integrand θ t) t := by
  have hFa : HasDerivAt (fun t => Fanti θ (θ - t)) (-F θ (θ - t)) t := by
    exact (hasDerivAt_Fanti hs hc (θ - t)).comp_const_sub θ t
  have h := (((((hasDerivAt_Ca1 hs hc t).mul (hasDerivAt_Ca2 hs hc t)).add
    ((hasDerivAt_Cb1 hs hc t).mul (hasDerivAt_Cb2 hs hc t))).add
    ((hasDerivAt_Q1 hs hc t).mul (hasDerivAt_Q2 hs hc t))).div_const 2).add
    (((hasDerivAt_Fanti hs hc t).sub hFa).div_const (2 * sin θ))
  refine h.congr_deriv ?_
  have haC := aval_Ca_self θ t
  have haQ := aval_Q_self hs t
  have hbC := bval_Cb_self θ t
  have hbQ := bval_Q_self θ t
  simp only [aval, bval] at haC haQ hbC hbQ
  have hG : G θ t = F θ (θ - t) := rfl
  unfold integrand
  rw [← hG]
  field_simp
  linear_combination (-(G θ t)) * (haC - haQ) + (-(F θ t)) * (hbC - hbQ)

theorem integral_integrand (h0 : 0 < θ) (h1 : θ < π / 2) :
    ∫ t in (0)..θ, integrand θ t = A₁ θ := by
  have hs := (sin_pos_of_acute h0 h1).ne'
  have hc := (cos_pos_of_acute h0 h1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Ψ hs hc t)
    (by
      have := continuous_F θ; have := continuous_G θ; have := continuous_Ca1 hs hc
      have := continuous_Cb1 hs hc; have := continuous_Q2 hs hc
      unfold integrand; exact Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [A₁_eq hs hc, Ψ, Ψ, Ca1_self hc, Ca2_self hc, Cb2_self hs, Q1_self hs hc, Q2_self hs hc,
    Ca1_zero, Ca2_zero hs, Cb1_zero hc, Cb2_zero hc, Q1_zero hs hc, Q2_zero hc, sub_self,
    sub_zero, Fanti, Fanti, mul_comm θ (cos θ / sin θ)]
  simp only [mul_zero, mul_one, add_zero, exp_zero, sub_zero]
  field_simp
  ring

/-- **Theorem 8.1.3** (area part): for `0 < θ ≤ φ*`, the one-phase sofa `S_θ` has area
`A₁(θ)`. -/
theorem volume_onePhaseSofa (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ φStar) :
    volume (onePhaseSofa θ) = ENNReal.ofReal (A₁ θ) := by
  have h1' : θ < π / 2 := lt_of_le_of_lt h1 φStar_lt_pi_div_two'
  have hs := sin_pos_of_acute h0 h1'
  have hc := cos_pos_of_acute h0 h1'
  -- `S_θ ⊆ K`
  have hsub : onePhaseSofa θ ⊆ cap θ := fun p hp =>
    ((mem_onePhaseSofa_iff h0 hs.ne' hc.ne' p).mp hp).1
  have hadd : volume (onePhaseSofa θ) + volume (cap θ \ onePhaseSofa θ) =
      volume (onePhaseSofa θ ∪ cap θ) :=
    measure_add_sdiff (isClosed_sofaOfArm θ (onePhaseArm θ)).measurableSet.nullMeasurableSet _
  rw [union_eq_right.mpr hsub, volume_cap h0 h1', volume_niche h0 h1] at hadd
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd,
    ← ENNReal.ofReal_sub _ (integral_Yq_nonneg h0 h1')]
  congr 1
  -- reduce to the integral identity
  obtain ⟨hR, eR⟩ := integral_Rk h0 h1'
  obtain ⟨hL, eL⟩ := integral_Lk h0 h1'
  obtain ⟨-, eY⟩ := integral_Yq h0 h1'
  rw [integral_sub hR hL, eR, eL, eY, ← integral_integrand h0 h1',
    intervalIntegral.integral_of_le h0.le, ← integral_Icc_eq_integral_Ioc]
  have hcont : ∀ g : ℝ → ℝ, Continuous g → IntegrableOn g (Icc 0 θ) :=
    fun g hg => hg.continuousOn.integrableOn_Icc
  have := continuous_F θ; have := continuous_G θ; have := continuous_Ca1 hs.ne' hc.ne'
  have := continuous_Cb1 hs.ne' hc.ne'; have := continuous_Q2 hs.ne' hc.ne'
  rw [← integral_sub (hcont _ (by fun_prop)) (hcont _ (by fun_prop)),
    ← integral_sub (by exact (hcont _ (by fun_prop)).sub (hcont _ (by fun_prop)))
      (hcont _ (by fun_prop))]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hF := F_pos h0 h1' (t := u) hu.1
  have hG := G_pos h0 h1' (t := u) hu.2
  have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, pi_pos])
  have hsu' : 0 ≤ sin (θ - u) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hu.1, pi_pos])
  have hcu : 0 ≤ cos u := cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩
  have hcu' : 0 ≤ cos (θ - u) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [hu.2, pi_pos], by linarith [hu.1]⟩
  simp only [integrand]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hG.le hsu') hs.le), neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg hF.le hsu) hs.le), neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (add_nonneg (mul_nonneg hG.le hcu') (mul_nonneg hF.le hcu)) hs.le)]

end

end OnePhase

end AngledSofa
