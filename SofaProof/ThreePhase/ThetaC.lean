import SofaProof.ThreePhase.Theta2
import SofaProof.Teardrop.Basic
import SofaProof.Monotonicity.Teardrop

/-!
# The crossing angle `θc`: Theorems 13.6.1(e) and 13.6.5(b)

Let `G₃(θ) = threePhaseArea θ t₁(θ)` be the three-phase area at the matching root of
Theorem 13.6.1(a) and `T = Tarea` the teardrop area of Theorem 14.1.3.

* `continuous_threePhaseAngle_obt`, `continuousOn_G3`, `continuousOn_Tarea`: the matching root,
  `G₃` and `T` are continuous on `(π/2, π)`.
* `G3_θ₀`: at `θ = 2π/3` (where `κ₃² = 0`) the area has the closed form `Φ₀(h)`,
  `h = π/3 - t₁`; with `0.27 < t₁ < 0.3` this gives `1.8 < G₃(2π/3) < 2.05`
  (`G3_θ₀_bounds`).
* `Tarea_θ₀_lt : T(2π/3) < 1.8` and `Tarea_θR_gt : 2.05 < T(arccos (-4/5))`.
* `G3StrictAnti`: Theorem 13.6.1(e), the strict decrease of `G₃` on `I₃` (paper: Lemma 15.3.1),
  kept as a named hypothesis.
* `thetaC_existsUnique`: Theorem 13.6.5(b), `∃! x, ThetaCSpec x`, given `G3StrictAnti` and
  Lemma 14.3.2 (`Monotonicity.Tarea_strictMonoOn_threePhaseRange`). The sign change of
  `G₃ - T` is taken on `[2π/3, arccos (-4/5)]`, in place of the comparison angles `3π/4` and
  `θ₊` of Lemma 15.3.2.
* `θ₂_lt_θc'`, `θc_lt_pi'`, `two_pi_div_three_lt_θc`, `G3_θc`, and `hG3_of` (the three-phase
  branch of Corollary 22.2.1: `sofaConstant` strictly decreasing on `[θ₂, θc]`).
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology

namespace ThreePhaseMatch

/-- The three-phase area `G₃(θ)` at the matching root (Theorem 13.6.1(e)). -/
def G3 (θ : ℝ) : ℝ := threePhaseArea θ (threePhaseAngle θ)

/-! ## Continuity of the matching root -/

lemma continuous_Pm_obt (t : ℝ) : Continuous fun x : Obt => Pm (x : ℝ) t := by
  have hξ : Continuous fun x : Obt => (x : ℝ) / 2 - t :=
    (continuous_subtype_val.div_const 2).sub continuous_const
  have hC := continuous_C₀_obt.comp (continuous_id.prodMk hξ)
  have hS := continuous_S₁_obt hξ
  have h1 : Continuous fun x : Obt => sin (x : ℝ) := continuous_sin.comp continuous_subtype_val
  have h2 : Continuous fun x : Obt => dd (x : ℝ) := by unfold dd; fun_prop
  have h3 : Continuous fun x : Obt => bb (x : ℝ) := by unfold bb; fun_prop
  unfold Pm Dm
  exact ((h3.mul continuous_const).sub continuous_const |>.sub (h1.mul continuous_const)).mul
    ((h1.mul hC).add (h2.mul hS)) |>.sub ((h1.mul continuous_const).mul hS)

lemma continuous_threePhaseAngle_obt : Continuous fun x : Obt => threePhaseAngle (x : ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have h1 := threePhaseAngle_spec x₀.2.1 x₀.2.2
  obtain ⟨⟨h10, h11⟩, _⟩ := (spec_iff x₀.2.1 x₀.2.2).1 h1
  set t₀ := threePhaseAngle (x₀ : ℝ) with ht₀
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · -- eventually `a < t₁(x)`
    set a' := max a (t₀ / 2) with ha'
    have ha'0 : 0 < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ha't : a' < t₀ := max_lt ha (by linarith)
    have hP : 0 < Pm (x₀ : ℝ) a' := Pm_pos_of_lt_root x₀.2.1 x₀.2.2 h1 ha'0 ha't
    filter_upwards [(continuous_Pm_obt a').continuousAt.eventually (lt_mem_nhds hP),
      (continuous_subtype_val.continuousAt (x := x₀)).eventually
        (lt_mem_nhds (show 2 * a' < (x₀ : ℝ) by linarith))] with x hx hx2
    have h1x := threePhaseAngle_spec x.2.1 x.2.2
    obtain ⟨⟨_, _⟩, hz⟩ := (spec_iff x.2.1 x.2.2).1 h1x
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · rcases (show threePhaseAngle (x : ℝ) < a' ∨ threePhaseAngle (x : ℝ) = a' from
        (le_trans hlt.le (le_max_left _ _)).lt_or_eq) with h' | h'
      · have := Pm_neg_of_root_lt x.2.1 x.2.2 h1x (by linarith) h'
        linarith
      · rw [h'] at hz; linarith
    · rcases (show threePhaseAngle (x : ℝ) < a' ∨ threePhaseAngle (x : ℝ) = a' from
        (le_trans heq.le (le_max_left _ _)).lt_or_eq) with h' | h'
      · have := Pm_neg_of_root_lt x.2.1 x.2.2 h1x (by linarith) h'
        linarith
      · rw [h'] at hz; linarith
  · -- eventually `t₁(x) < b`
    set b' := min b ((t₀ + (x₀ : ℝ) / 2) / 2) with hb'
    have hb't : t₀ < b' := lt_min hb (by linarith)
    have hb'h : b' < (x₀ : ℝ) / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hP : Pm (x₀ : ℝ) b' < 0 := Pm_neg_of_root_lt x₀.2.1 x₀.2.2 h1 hb'h hb't
    filter_upwards [(continuous_Pm_obt b').continuousAt.eventually (gt_mem_nhds hP),
      (continuous_subtype_val.continuousAt (x := x₀)).eventually
        (lt_mem_nhds (show 2 * b' < (x₀ : ℝ) by linarith))] with x hx hx2
    have h1x := threePhaseAngle_spec x.2.1 x.2.2
    obtain ⟨⟨_, _⟩, hz⟩ := (spec_iff x.2.1 x.2.2).1 h1x
    by_contra hle
    push Not at hle
    have hb'0 : 0 < b' := by linarith
    rcases (le_trans (min_le_left _ _) hle).lt_or_eq with h' | h'
    · have := Pm_pos_of_lt_root x.2.1 x.2.2 h1x hb'0 h'
      linarith
    · rw [← h'] at hz; linarith

/-! ## Continuity of the three-phase area -/

lemma continuous_S₁_obt₂ : Continuous fun p : Obt × ℝ => S₁ (p.1 : ℝ) p.2 := by
  unfold S₁
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : Obt × ℝ) (t : ℝ) => C₀ (p.1 : ℝ) t)
    (continuous_C₀_obt.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_snd

lemma continuous_C₂_obt : Continuous fun p : Obt × ℝ => C₂ (p.1 : ℝ) p.2 := by
  unfold C₂
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : Obt × ℝ) (t : ℝ) => S₁ (p.1 : ℝ) t)
    (continuous_S₁_obt₂.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
    continuous_snd

/-- `C₀ θ h > 0` for an obtuse `θ` and `0 ≤ h < π/2`. -/
lemma C₀_pos_small {θ h : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (h0 : 0 ≤ h) (hh : h < π / 2) :
    0 < C₀ θ h := by
  rcases le_or_gt 0 (kappa3Sq θ) with hK | hK
  · exact C₀_pos_of_nonneg hK
  · rw [C₀_of_neg hK]
    have h1 := neg_one_lt_kappa3Sq θ (sin_pos' hθ1 hθ2).ne'
    have h2 : sqrt (-kappa3Sq θ) ≤ 1 := by
      rw [sqrt_le_one]; linarith
    have h3 : 0 ≤ sqrt (-kappa3Sq θ) * h := by positivity
    have h4 : sqrt (-kappa3Sq θ) * h ≤ h := by nlinarith
    exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩

/-- The integrand of `threePhaseArea` on the middle phase `(t₁, θ - t₁]`. -/
def coreIntegrand (θ s t : ℝ) : ℝ :=
  (1 + (armMiddle θ (θ / 2 - s) ((tan (θ / 2) + gI θ (lam3 θ s) s) / 2) (t - θ / 2) -
    tan (θ / 2)) / sin θ) / 2 * (1 + cos t)

lemma integral_phaseI (t₁ : ℝ) : (∫ t in (0 : ℝ)..t₁, 1 / 2 * (1 + cos t)) = (t₁ + sin t₁) / 2 := by
  have h : ∀ x ∈ uIcc (0 : ℝ) t₁, HasDerivAt (fun t => (t + sin t) / 2) (1 / 2 * (1 + cos x)) x :=
    fun x _ => (((hasDerivAt_id' x).add (hasDerivAt_sin x)).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul (continuous_const.add continuous_cos)).intervalIntegrable _ _)]
  simp

lemma threePhaseArea_eq {θ t₁ : ℝ} (h : t₁ ≤ θ - t₁) :
    threePhaseArea θ t₁ = (t₁ + sin t₁) / 2 + ∫ t in t₁..(θ - t₁), coreIntegrand θ t₁ t := by
  unfold threePhaseArea
  rw [integral_phaseI]
  congr 1
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le h] at ht
  simp only [threePhaseArm, coreIntegrand, if_neg (not_le.2 ht.1), if_pos ht.2]

lemma G3_eq {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    G3 θ = (threePhaseAngle θ + sin (threePhaseAngle θ)) / 2 +
      ∫ t in threePhaseAngle θ..(θ - threePhaseAngle θ), coreIntegrand θ (threePhaseAngle θ) t := by
  obtain ⟨⟨_, h2⟩, _⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  exact threePhaseArea_eq (by linarith)

/-- The phase-boundary average `P₂ = (τ + g_I(t₁))/2` at the matching root. -/
def P2c (θ : ℝ) : ℝ :=
  (tan (θ / 2) + gI θ (lam3 θ (threePhaseAngle θ)) (threePhaseAngle θ)) / 2

/-- The half-length `h = θ/2 - t₁` of the middle phase at the matching root. -/
def hc (θ : ℝ) : ℝ := θ / 2 - threePhaseAngle θ

/-- The constant term of the middle arm. -/
def pcoef (θ : ℝ) : ℝ := (P2c θ - K₀ θ * C₂ θ (hc θ)) / C₀ θ (hc θ)

/-- The coefficient `D` of the middle arm. -/
def Dcoef (θ : ℝ) : ℝ := (kappa3Sq θ * P2c θ + K₀ θ) / C₀ θ (hc θ)

/-- The coefficient of `S₁` in the middle arm. -/
def Ecoef (θ : ℝ) : ℝ := sin θ * Dcoef θ / (cos θ - 1 / 2)

lemma coreIntegrand_eq (θ t : ℝ) : coreIntegrand θ (threePhaseAngle θ) t =
    (1 + (pcoef θ + Dcoef θ * C₂ θ (t - θ / 2) + Ecoef θ * S₁ θ (t - θ / 2) - tan (θ / 2)) /
      sin θ) / 2 * (1 + cos t) := rfl

lemma spec_obt (x : Obt) : 0 < threePhaseAngle (x : ℝ) ∧ threePhaseAngle (x : ℝ) < (x : ℝ) / 2 :=
  ((spec_iff x.2.1 x.2.2).1 (threePhaseAngle_spec x.2.1 x.2.2)).1

lemma continuous_tan_half_obt : Continuous fun x : Obt => tan ((x : ℝ) / 2) := by
  have : (fun x : Obt => tan ((x : ℝ) / 2)) =
      fun x : Obt => sin ((x : ℝ) / 2) / cos ((x : ℝ) / 2) := by
    funext x; rw [tan_eq_sin_div_cos]
  rw [this]
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => (cos_half_pos x.2.1 x.2.2).ne'

lemma continuous_P2c_obt : Continuous fun x : Obt => P2c (x : ℝ) := by
  have hx : Continuous fun x : Obt => (x : ℝ) := continuous_subtype_val
  have ht₁ := continuous_threePhaseAngle_obt
  have hsin : Continuous fun x : Obt => sin (x : ℝ) := continuous_sin.comp hx
  have hsne : ∀ x : Obt, sin (x : ℝ) ≠ 0 := fun x => (sin_pos_obt x).ne'
  have hsin₁ : Continuous fun x : Obt => sin (threePhaseAngle (x : ℝ)) := continuous_sin.comp ht₁
  have hsin₁ne : ∀ x : Obt, sin (threePhaseAngle (x : ℝ)) ≠ 0 := by
    intro x
    obtain ⟨h1, h2⟩ := spec_obt x
    exact (sin_pos_of_pos_of_lt_pi h1 (by linarith [x.2.2])).ne'
  have hlam : Continuous fun x : Obt => lam3 (x : ℝ) (threePhaseAngle (x : ℝ)) := by
    unfold lam3
    refine Continuous.div ?_ ((continuous_const.mul hsin).mul hsin₁) fun x => ?_
    · exact (continuous_const.sub (continuous_const.mul (continuous_cos.comp hx))).sub
        (continuous_cos.comp ht₁)
    · exact mul_ne_zero (mul_ne_zero two_ne_zero (hsne x)) (hsin₁ne x)
  have hgI : Continuous fun x : Obt =>
      gI (x : ℝ) (lam3 (x : ℝ) (threePhaseAngle (x : ℝ))) (threePhaseAngle (x : ℝ)) := by
    unfold gI
    refine ((hsin₁.neg.div_const 2).sub ?_).add (hlam.mul (continuous_sin.comp (hx.sub ht₁)))
    refine Continuous.div ?_ (continuous_const.mul hsin) fun x => ?_
    · exact (continuous_cos.comp hx).mul (continuous_const.add (continuous_cos.comp ht₁))
    · exact mul_ne_zero two_ne_zero (hsne x)
  exact (continuous_tan_half_obt.add hgI).div_const 2

lemma continuous_hc_obt : Continuous fun x : Obt => hc (x : ℝ) :=
  (continuous_subtype_val.div_const 2).sub continuous_threePhaseAngle_obt

lemma continuous_C₀hc_obt : Continuous fun x : Obt => C₀ (x : ℝ) (hc (x : ℝ)) := by
  have h := continuous_C₀_obt.comp (continuous_id.prodMk continuous_hc_obt)
  exact h

lemma C₀hc_ne (x : Obt) : C₀ (x : ℝ) (hc (x : ℝ)) ≠ 0 := by
  obtain ⟨h1, h2⟩ := spec_obt x
  exact (C₀_pos_small x.2.1 x.2.2 (by unfold hc; linarith) (by unfold hc; linarith [x.2.2])).ne'

lemma continuous_K₀_obt : Continuous fun x : Obt => K₀ (x : ℝ) := by
  unfold K₀
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact mul_ne_zero two_ne_zero (pow_ne_zero 3 (sin_pos_obt x).ne')

lemma continuous_pcoef_obt : Continuous fun x : Obt => pcoef (x : ℝ) :=
  (continuous_P2c_obt.sub (continuous_K₀_obt.mul
    (continuous_C₂_obt.comp (continuous_id.prodMk continuous_hc_obt)))).div
    continuous_C₀hc_obt C₀hc_ne

lemma continuous_Dcoef_obt : Continuous fun x : Obt => Dcoef (x : ℝ) :=
  ((continuous_kappa3Sq_obt.mul continuous_P2c_obt).add continuous_K₀_obt).div
    continuous_C₀hc_obt C₀hc_ne

lemma continuous_Ecoef_obt : Continuous fun x : Obt => Ecoef (x : ℝ) := by
  refine ((continuous_sin.comp continuous_subtype_val).mul continuous_Dcoef_obt).div
    (by fun_prop) fun x => ?_
  have := cos_neg' x.2.1 x.2.2; linarith

lemma continuous_coreIntegrand_obt :
    Continuous fun p : Obt × ℝ => coreIntegrand (p.1 : ℝ) (threePhaseAngle (p.1 : ℝ)) p.2 := by
  have hx : Continuous fun p : Obt × ℝ => ((p.1 : Obt) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hξ : Continuous fun p : Obt × ℝ => (p.1, p.2 - (p.1 : ℝ) / 2) :=
    continuous_fst.prodMk (continuous_snd.sub (hx.div_const 2))
  have hC₂ξ : Continuous fun p : Obt × ℝ => C₂ (p.1 : ℝ) (p.2 - (p.1 : ℝ) / 2) :=
    continuous_C₂_obt.comp hξ
  have hS₁ξ : Continuous fun p : Obt × ℝ => S₁ (p.1 : ℝ) (p.2 - (p.1 : ℝ) / 2) :=
    continuous_S₁_obt₂.comp hξ
  have hnum : Continuous fun p : Obt × ℝ => pcoef (p.1 : ℝ) + Dcoef (p.1 : ℝ) *
      C₂ (p.1 : ℝ) (p.2 - (p.1 : ℝ) / 2) + Ecoef (p.1 : ℝ) * S₁ (p.1 : ℝ) (p.2 - (p.1 : ℝ) / 2) -
      tan ((p.1 : ℝ) / 2) :=
    (((continuous_pcoef_obt.comp continuous_fst).add
      ((continuous_Dcoef_obt.comp continuous_fst).mul hC₂ξ)).add
      ((continuous_Ecoef_obt.comp continuous_fst).mul hS₁ξ)).sub
      (continuous_tan_half_obt.comp continuous_fst)
  have hdiv : Continuous fun p : Obt × ℝ => (pcoef (p.1 : ℝ) + Dcoef (p.1 : ℝ) *
      C₂ (p.1 : ℝ) (p.2 - (p.1 : ℝ) / 2) + Ecoef (p.1 : ℝ) * S₁ (p.1 : ℝ) (p.2 - (p.1 : ℝ) / 2) -
      tan ((p.1 : ℝ) / 2)) / sin (p.1 : ℝ) :=
    hnum.div (continuous_sin.comp hx) fun p => (sin_pos_obt p.1).ne'
  simp only [coreIntegrand_eq]
  exact ((continuous_const.add hdiv).div_const 2).mul
    (continuous_const.add (continuous_cos.comp continuous_snd))

lemma continuous_G3_obt : Continuous fun x : Obt => G3 (x : ℝ) := by
  have hf := continuous_coreIntegrand_obt
  have hfun : (fun x : Obt => G3 (x : ℝ)) = fun x : Obt =>
      (threePhaseAngle (x : ℝ) + sin (threePhaseAngle (x : ℝ))) / 2 +
        ((∫ t in (0 : ℝ)..((x : ℝ) - threePhaseAngle (x : ℝ)),
            coreIntegrand (x : ℝ) (threePhaseAngle (x : ℝ)) t) -
          ∫ t in (0 : ℝ)..(threePhaseAngle (x : ℝ)),
            coreIntegrand (x : ℝ) (threePhaseAngle (x : ℝ)) t) := by
    funext x
    have hc : Continuous fun t => coreIntegrand (x : ℝ) (threePhaseAngle (x : ℝ)) t := by
      have h := hf.comp ((continuous_const (y := x)).prodMk continuous_id)
      exact h
    rw [G3_eq x.2.1 x.2.2, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  rw [hfun]
  have ht₁ := continuous_threePhaseAngle_obt
  refine ((ht₁.add (continuous_sin.comp ht₁)).div_const 2).add (Continuous.sub ?_ ?_)
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : Obt) (t : ℝ) => coreIntegrand (x : ℝ) (threePhaseAngle (x : ℝ)) t) hf
      (continuous_subtype_val.sub ht₁)
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (x : Obt) (t : ℝ) => coreIntegrand (x : ℝ) (threePhaseAngle (x : ℝ)) t) hf ht₁

lemma continuousOn_G3 : ContinuousOn G3 (Ioo (π / 2) π) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_G3_obt

/-! ## Continuity of the teardrop area -/

lemma teardropAngle (x : Obt) : Teardrop.Angle (x : ℝ) := ⟨x.2.1.le, x.2.2⟩

lemma Tarea_den_pos {θ : ℝ} (h : Teardrop.Angle θ) :
    0 < Teardrop.sigmaHat θ * cos (Teardrop.X θ) + (2 + cos θ) * sin (Teardrop.X θ) := by
  have h1 := h.sigmaHat_pos
  have h2 := h.cos_X_nonneg
  have h3 := h.sin_X_pos
  have h4 := h.neg_one_lt_cos
  have : 0 < (2 + cos θ) * sin (Teardrop.X θ) := mul_pos (by linarith) h3
  nlinarith

lemma continuous_sigmaHat_obt : Continuous fun x : Obt => Teardrop.sigmaHat (x : ℝ) := by
  unfold Teardrop.sigmaHat; fun_prop

lemma continuous_X_obt : Continuous fun x : Obt => Teardrop.X (x : ℝ) := by
  unfold Teardrop.X
  exact Continuous.div ((continuous_const.sub continuous_subtype_val).mul continuous_sigmaHat_obt)
    (by fun_prop)
    fun x => mul_ne_zero two_ne_zero (sin_pos_obt x).ne'

lemma continuous_Tarea_obt : Continuous fun x : Obt => Tarea (x : ℝ) := by
  have hx : Continuous fun x : Obt => (x : ℝ) := continuous_subtype_val
  have hc : Continuous fun x : Obt => cos (x : ℝ) := continuous_cos.comp hx
  have hσ := continuous_sigmaHat_obt
  have hX := continuous_X_obt
  have hcX : Continuous fun x : Obt => cos (Teardrop.X (x : ℝ)) := continuous_cos.comp hX
  have hsX : Continuous fun x : Obt => sin (Teardrop.X (x : ℝ)) := continuous_sin.comp hX
  have h2c : ∀ x : Obt, 2 + cos (x : ℝ) ≠ 0 := fun x => by
    have := (teardropAngle x).neg_one_lt_cos; linarith
  unfold Tarea
  refine Continuous.add ((continuous_const.sub hx).div (continuous_const.add hc) h2c) ?_
  refine Continuous.div ?_ ?_ fun x => ?_
  · exact ((((continuous_const.add hc).mul (continuous_const.sub (continuous_const.mul hc))).mul
      hσ).mul hcX).add ((((continuous_const.sub (continuous_const.mul hc)).sub (hc.pow 2)).sub
      (continuous_const.mul (hc.pow 3))).mul hsX)
  · exact ((continuous_const.mul (continuous_sin.comp hx)).mul (continuous_const.add hc)).mul
      ((hσ.mul hcX).add ((continuous_const.add hc).mul hsX))
  · have h1 := sin_pos_obt x
    have h2 := Tarea_den_pos (teardropAngle x)
    have h3 := h2c x
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero h1.ne') h3) h2.ne'

lemma continuousOn_Tarea : ContinuousOn Tarea (Ioo (π / 2) π) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_Tarea_obt

/-! ## The three-phase area at `θ = 2π/3`

At `θ = 2π/3` we have `κ₃² = 0`, so `C₀ = 1`, `S₁(ξ) = ξ`, `C₂(ξ) = ξ²/2`, and the three-phase
area has a closed form in `h = π/3 - t₁`. -/

lemma kappa3Sq_θ₀ : kappa3Sq (2 * π / 3) = 0 := by
  unfold kappa3Sq; rw [cos_two_pi_div_three']; norm_num

lemma C₀_θ₀ (ξ : ℝ) : C₀ (2 * π / 3) ξ = 1 := by simp [C₀, kappa3Sq_θ₀]

lemma S₁_θ₀ (ξ : ℝ) : S₁ (2 * π / 3) ξ = ξ := S₁_of_eq_zero kappa3Sq_θ₀ ξ

lemma C₂_θ₀ (ξ : ℝ) : C₂ (2 * π / 3) ξ = ξ ^ 2 / 2 := by
  unfold C₂; simp only [S₁_θ₀, integral_id]; ring

lemma sqrt3_sq : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)

lemma K₀_θ₀ : K₀ (2 * π / 3) = -(sqrt 3 / 3) := by
  unfold K₀; rw [cos_two_pi_div_three', sin_two_pi_div_three']
  have h3 := sqrt3_sq
  have hp : 0 < sqrt 3 := by positivity
  rw [div_eq_iff (by positivity)]
  have : sqrt 3 ^ 3 = 3 * sqrt 3 := by rw [pow_succ, h3]
  rw [div_pow, this]
  linear_combination (1 / 4 : ℝ) * h3

lemma tan_θ₀ : tan (2 * π / 3 / 2) = sqrt 3 := by
  rw [show 2 * π / 3 / 2 = π / 3 by ring, tan_pi_div_three]

lemma Pm_θ₀ (t : ℝ) : Pm (2 * π / 3) t =
    sqrt 3 / 2 * (cos t - 1 / 2 - sqrt 3 / 2 * sin t - sin t * (π / 3 - t)) := by
  unfold Pm Dm bb dd
  rw [cos_two_pi_div_three', sin_two_pi_div_three', C₀_θ₀, S₁_θ₀]
  ring

lemma sqrt3_bounds : 1.732 < sqrt 3 ∧ sqrt 3 < 1.7321 := by
  constructor
  · rw [lt_sqrt (by norm_num)]; norm_num
  · rw [sqrt_lt' (by norm_num)]; norm_num

lemma cos_le_quartic {x : ℝ} (hx : |x| ≤ 1) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
  have := (abs_le.1 (cos_bound hx)).2
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4] at this; linarith

lemma Pm_θ₀_left : 0 < Pm (2 * π / 3) 0.27 := by
  rw [Pm_θ₀]
  have hc := one_sub_sq_div_two_le_cos (x := (0.27 : ℝ))
  have hs := sin_le (show (0 : ℝ) ≤ 0.27 by norm_num)
  have hs0 := sin_pos_of_pos_of_lt_pi (show (0 : ℝ) < 0.27 by norm_num)
    (by linarith [pi_gt_three])
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have hpi := pi_lt_d6
  have hf : sqrt 3 / 2 + (π / 3 - 0.27) < 1.6433 := by linarith
  have : sin 0.27 * (sqrt 3 / 2 + (π / 3 - 0.27)) ≤ 0.27 * 1.6433 :=
    mul_le_mul hs hf.le (by linarith [pi_gt_three]) (by norm_num)
  have : 0 < cos 0.27 - 1 / 2 - sqrt 3 / 2 * sin 0.27 - sin 0.27 * (π / 3 - 0.27) := by
    nlinarith
  positivity

lemma Pm_θ₀_right : Pm (2 * π / 3) 0.3 < 0 := by
  rw [Pm_θ₀]
  have hc := cos_le_quartic (x := (0.3 : ℝ)) (by norm_num [abs_of_pos])
  have hs := sin_gt_sub_cube (x := (0.3 : ℝ)) (by norm_num)
  obtain ⟨h1, h2⟩ := sqrt3_bounds
  have hpi := pi_gt_d6
  have hf : 1.6131 < sqrt 3 / 2 + (π / 3 - 0.3) := by linarith
  have : (0.3 - 0.3 ^ 3 / 6) * 1.6131 ≤ sin 0.3 * (sqrt 3 / 2 + (π / 3 - 0.3)) :=
    mul_le_mul hs.le hf.le (by norm_num) (by linarith)
  have : cos 0.3 - 1 / 2 - sqrt 3 / 2 * sin 0.3 - sin 0.3 * (π / 3 - 0.3) < 0 := by
    nlinarith
  have h3 : 0 < sqrt 3 / 2 := by positivity
  nlinarith

lemma t₁_θ₀_bounds :
    0.27 < threePhaseAngle (2 * π / 3) ∧ threePhaseAngle (2 * π / 3) < 0.3 := by
  obtain ⟨hθ1, hθ2⟩ := two_pi_div_three_mem
  have hspec := threePhaseAngle_spec hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 hspec
  have hpi := pi_gt_d6
  constructor
  · by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := Pm_neg_of_root_lt hθ1 hθ2 hspec (by linarith) hlt
      linarith [Pm_θ₀_left]
    · rw [heq] at hz; linarith [Pm_θ₀_left]
  · by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := Pm_pos_of_lt_root hθ1 hθ2 hspec (by norm_num) hlt
      linarith [Pm_θ₀_right]
    · rw [← heq] at hz; linarith [Pm_θ₀_right]

lemma P2c_θ₀ : P2c (2 * π / 3) = sqrt 3 + hc (2 * π / 3) / 2 := by
  obtain ⟨hθ1, hθ2⟩ := two_pi_div_three_mem
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  set t₁ := threePhaseAngle (2 * π / 3) with ht₁
  have hst : 0 < sin t₁ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hg := gI_lam3 hst.ne' (sin_pos' hθ1 hθ2).ne' (one_add_cos_pos hθ1 hθ2).ne'
    (tan_half_mul' hθ1 hθ2)
  rw [tan_θ₀, sin_two_pi_div_three'] at hg
  have hb : bb (2 * π / 3) = 1 := by unfold bb; rw [cos_two_pi_div_three']; norm_num
  rw [hb] at hg
  rw [Pm_θ₀] at hz
  have h3 : 0 < sqrt 3 := by positivity
  have hz' : cos t₁ - 1 / 2 - sqrt 3 / 2 * sin t₁ - sin t₁ * (π / 3 - t₁) = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · linarith
    · exact h
  have : gI (2 * π / 3) (lam3 (2 * π / 3) t₁) t₁ - sqrt 3 = π / 3 - t₁ := by
    apply mul_left_cancel₀ hst.ne'
    linarith
  unfold P2c hc
  rw [tan_θ₀, ← ht₁]
  linarith

lemma coreIntegrand_θ₀ (t : ℝ) : coreIntegrand (2 * π / 3) (threePhaseAngle (2 * π / 3)) t =
    1 / 2 * (1 + (hc (2 * π / 3) + (t - π / 3)) * sqrt 3 / 3 +
      (hc (2 * π / 3) ^ 2 - (t - π / 3) ^ 2) / 3) * (1 + cos t) := by
  rw [coreIntegrand_eq]
  simp only [pcoef, Ecoef, Dcoef, P2c_θ₀, C₀_θ₀, C₂_θ₀, S₁_θ₀, kappa3Sq_θ₀, K₀_θ₀, tan_θ₀,
    sin_two_pi_div_three', cos_two_pi_div_three']
  have h3 := sqrt3_sq
  have hp : 0 < sqrt 3 := by positivity
  set h := hc (2 * π / 3)
  have key : (sqrt 3 + h / 2 - -(sqrt 3 / 3) * (h ^ 2 / 2)) / 1 +
      (0 * (sqrt 3 + h / 2) + -(sqrt 3 / 3)) / 1 * ((t - 2 * π / 3 / 2) ^ 2 / 2) +
      sqrt 3 / 2 * ((0 * (sqrt 3 + h / 2) + -(sqrt 3 / 3)) / 1) / (-(1 / 2) - 1 / 2) *
        (t - 2 * π / 3 / 2) - sqrt 3 =
      sqrt 3 / 2 * ((h + (t - π / 3)) * sqrt 3 / 3 + (h ^ 2 - (t - π / 3) ^ 2) / 3) := by
    linear_combination (-(h / 6)) * h3
  rw [key, mul_div_cancel_left₀ _ (by positivity : sqrt 3 / 2 ≠ 0)]
  ring

/-- An antiderivative of the middle-phase integrand at `θ = 2π/3`. -/
def Rθ₀ (h t : ℝ) : ℝ :=
  (h ^ 2 / 6 + h * sqrt 3 / 6 + 1 / 2) * (t - π / 3) + sqrt 3 / 12 * (t - π / 3) ^ 2 -
    (t - π / 3) ^ 3 / 18 +
    (1 / 2 * (1 + (h + (t - π / 3)) * sqrt 3 / 3 + (h ^ 2 - (t - π / 3) ^ 2) / 3) + 1 / 3) * sin t +
    (sqrt 3 / 6 - (t - π / 3) / 3) * cos t

lemma hasDerivAt_Rθ₀ (h t : ℝ) : HasDerivAt (Rθ₀ h)
    (1 / 2 * (1 + (h + (t - π / 3)) * sqrt 3 / 3 + (h ^ 2 - (t - π / 3) ^ 2) / 3) *
      (1 + cos t)) t := by
  have hu : HasDerivAt (fun x => x - π / 3) 1 t := (hasDerivAt_id' t).sub_const _
  have H1 := hu.const_mul (h ^ 2 / 6 + h * sqrt 3 / 6 + 1 / 2)
  have H2 := (hu.pow 2).const_mul (sqrt 3 / 12)
  have H3 := (hu.pow 3).div_const 18
  have HA := ((((hu.const_add h).mul_const (sqrt 3 / 3)).const_add 1).add
    (((hu.pow 2).const_sub (h ^ 2)).div_const 3)).const_mul (1 / 2) |>.add_const (1 / 3)
  have HB := (hu.div_const 3).const_sub (sqrt 3 / 6)
  have H := (((H1.add H2).sub H3).add (HA.mul (hasDerivAt_sin t))).add
    (HB.mul (hasDerivAt_cos t))
  refine (H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [Rθ₀, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
  · simp only [Pi.add_apply, Pi.pow_apply]; norm_num; ring

lemma integral_core_θ₀ :
    (∫ t in threePhaseAngle (2 * π / 3)..(2 * π / 3 - threePhaseAngle (2 * π / 3)),
      coreIntegrand (2 * π / 3) (threePhaseAngle (2 * π / 3)) t) =
      Rθ₀ (hc (2 * π / 3)) (2 * π / 3 - threePhaseAngle (2 * π / 3)) -
        Rθ₀ (hc (2 * π / 3)) (threePhaseAngle (2 * π / 3)) := by
  simp only [coreIntegrand_θ₀]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Rθ₀ _ x) (Continuous.intervalIntegrable ?_ _ _)
  fun_prop

/-- The closed form of the three-phase area at `θ = 2π/3`, in terms of `h = π/3 - t₁`. -/
def Φ₀ (h : ℝ) : ℝ :=
  2 * h ^ 3 / 9 + sqrt 3 * h ^ 2 / 3 + h * (sqrt 3 * sin h + cos h) / 6 + h / 2 + sin h / 12 +
    sqrt 3 * cos h / 4 + π / 6

lemma G3_θ₀ : G3 (2 * π / 3) = Φ₀ (hc (2 * π / 3)) := by
  obtain ⟨hθ1, hθ2⟩ := two_pi_div_three_mem
  rw [G3_eq hθ1 hθ2, integral_core_θ₀]
  have ht : threePhaseAngle (2 * π / 3) = π / 3 - hc (2 * π / 3) := by unfold hc; ring
  have ht' : 2 * π / 3 - threePhaseAngle (2 * π / 3) = π / 3 + hc (2 * π / 3) := by
    unfold hc; ring
  rw [ht', ht]
  set h := hc (2 * π / 3)
  unfold Rθ₀ Φ₀
  simp only [sin_add, cos_add, sin_sub, cos_sub, sin_pi_div_three, cos_pi_div_three]
  linear_combination ((cos h * h - sin h) / 6) * sqrt3_sq

lemma hc_θ₀_bounds : 0.74 < hc (2 * π / 3) ∧ hc (2 * π / 3) < 0.78 := by
  obtain ⟨h1, h2⟩ := t₁_θ₀_bounds
  have := pi_gt_d6
  have := pi_lt_d6
  unfold hc
  constructor <;> linarith

lemma G3_θ₀_bounds : 1.8 < G3 (2 * π / 3) ∧ G3 (2 * π / 3) < 2.05 := by
  rw [G3_θ₀]
  obtain ⟨hl, hu⟩ := hc_θ₀_bounds
  set h := hc (2 * π / 3)
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have hpi1 := pi_gt_d6
  have hpi2 := pi_lt_d6
  have hs1 := sin_gt_sub_cube (x := h) (by linarith)
  have hs2 := sin_le (show 0 ≤ h by linarith)
  have hc1 := one_sub_sq_div_two_le_cos (x := h)
  have hc2 := cos_le_quartic (x := h) (by rw [abs_le]; constructor <;> linarith)
  have hsl : 0.67 < h - h ^ 3 / 6 := by nlinarith
  have hcl : 0.69 < 1 - h ^ 2 / 2 := by nlinarith
  have hcu : 1 - h ^ 2 / 2 + h ^ 4 * (5 / 96) < 0.75 := by nlinarith
  unfold Φ₀
  constructor
  · have a1 : 1.732 * (h - h ^ 3 / 6) ≤ sqrt 3 * sin h :=
      mul_le_mul r1.le hs1.le (by linarith) (by linarith)
    have a2 : 1.732 * (1 - h ^ 2 / 2) ≤ sqrt 3 * cos h :=
      mul_le_mul r1.le hc1 (by linarith) (by linarith)
    have a3 : h * (1.732 * (h - h ^ 3 / 6) + (1 - h ^ 2 / 2)) ≤ h * (sqrt 3 * sin h + cos h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a4 : 1.732 * h ^ 2 ≤ sqrt 3 * h ^ 2 :=
      mul_le_mul_of_nonneg_right r1.le (by positivity)
    nlinarith
  · have hcos0 : 0 ≤ cos h := by linarith
    have a1 : sqrt 3 * sin h ≤ 1.7321 * h :=
      mul_le_mul r2.le hs2 (by linarith) (by norm_num)
    have a2 : sqrt 3 * cos h ≤ 1.7321 * 0.75 :=
      mul_le_mul r2.le (by linarith) hcos0 (by norm_num)
    have a3 : h * (sqrt 3 * sin h + cos h) ≤ h * (1.7321 * h + 0.75) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a4 : sqrt 3 * h ^ 2 ≤ 1.7321 * h ^ 2 :=
      mul_le_mul_of_nonneg_right r2.le (by positivity)
    nlinarith

/-! ## Teardrop areas at `2π/3` and at the right end of `I₃` -/

lemma cos_ge_quartic {x : ℝ} (hx : |x| ≤ 1) : 1 - x ^ 2 / 2 - x ^ 4 * (5 / 96) ≤ cos x := by
  have := (abs_le.1 (cos_bound hx)).1
  have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  rw [h4] at this; linarith

lemma Tarea_θ₀_lt : Tarea (2 * π / 3) < 1.8 := by
  obtain ⟨hθ1, hθ2⟩ := two_pi_div_three_mem
  have hA : Teardrop.Angle (2 * π / 3) := ⟨hθ1.le, hθ2⟩
  have hσ := hA.sigmaHat_pos
  have hcX := hA.cos_X_nonneg
  have hsX := hA.sin_X_pos
  unfold Tarea
  rw [cos_two_pi_div_three', sin_two_pi_div_three']
  set A := Teardrop.sigmaHat (2 * π / 3) * cos (Teardrop.X (2 * π / 3)) with hAdef
  have hA0 : 0 ≤ A := mul_nonneg hσ.le hcX
  obtain ⟨r1, r2⟩ := sqrt3_bounds
  have hpi := pi_lt_d6
  have e1 : (π - 2 * π / 3) / (2 + -(1 / 2)) = 2 * π / 9 := by ring
  have hD : 0 < 4 * (sqrt 3 / 2) * (2 + -(1 / 2)) *
      (A + (2 + -(1 / 2)) * sin (Teardrop.X (2 * π / 3))) := by positivity
  have h2 : ((2 + -(1 / 2)) * (1 - 2 * -(1 / 2)) * Teardrop.sigmaHat (2 * π / 3) *
        cos (Teardrop.X (2 * π / 3)) + (4 - 4 * -(1 / 2) - (-(1 / 2)) ^ 2 - 2 * (-(1 / 2)) ^ 3) *
        sin (Teardrop.X (2 * π / 3))) /
      (4 * (sqrt 3 / 2) * (2 + -(1 / 2)) * (A + (2 + -(1 / 2)) * sin (Teardrop.X (2 * π / 3))))
        ≤ 0.77 := by
    rw [div_le_iff₀ hD]
    have : (2 + -(1 / 2)) * (1 - 2 * -(1 / 2)) * Teardrop.sigmaHat (2 * π / 3) *
        cos (Teardrop.X (2 * π / 3)) = 3 * A := by rw [hAdef]; ring
    rw [this]
    have hB : 0 < sin (Teardrop.X (2 * π / 3)) := hsX
    nlinarith
  rw [e1]
  linarith

lemma arccos_four_fifths_gt : 0.6 < arccos (4 / 5) := by
  have hc : 4 / 5 < cos 0.6 := by
    have := cos_ge_quartic (x := (0.6 : ℝ)) (by norm_num [abs_of_pos])
    norm_num at this ⊢; linarith
  have h1 : arccos (cos 0.6) = 0.6 := arccos_cos (by norm_num) (by linarith [pi_gt_three])
  rw [← h1]
  exact strictAntiOn_arccos ⟨by norm_num, by norm_num⟩
    ⟨by linarith [neg_one_le_cos (0.6 : ℝ)], cos_le_one _⟩ hc

lemma Tarea_θR_gt : 2.05 < Tarea (arccos (-(4 / 5))) := by
  set θR := arccos (-(4 / 5)) with hθR
  have hmem : θR ∈ threePhaseRange := ⟨arccos_le_arccos (by norm_num), le_rfl⟩
  obtain ⟨hθ1, hθ2, -, -⟩ := mem_range_bounds hmem
  have hA : Teardrop.Angle θR := ⟨hθ1.le, hθ2⟩
  have hcos : cos θR = -(4 / 5) := cos_arccos (by norm_num) (by norm_num)
  have hsin : sin θR = 3 / 5 := by
    rw [hθR, sin_arccos, show (1 : ℝ) - (-(4 / 5)) ^ 2 = (3 / 5) ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  have hγ : π - θR = arccos (4 / 5) := by rw [hθR, arccos_neg]; ring
  have hγ1 := arccos_four_fifths_gt
  have hσ : 1.833 < Teardrop.sigmaHat θR ∧ Teardrop.sigmaHat θR < 1.8331 := by
    unfold Teardrop.sigmaHat
    rw [hcos]
    constructor
    · rw [lt_sqrt (by norm_num)]; norm_num
    · rw [sqrt_lt' (by norm_num)]; norm_num
  have hX : 0.9 ≤ Teardrop.X θR := by
    unfold Teardrop.X
    rw [hsin, hγ, le_div_iff₀ (by norm_num)]
    nlinarith
  have hXu := hA.X_le_pi_div_two
  have hsX : 0.7785 ≤ sin (Teardrop.X θR) := by
    have h1 := sin_gt_sub_cube (x := (0.9 : ℝ)) (by norm_num)
    have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hXu hX
    norm_num at h1; linarith
  have hcX : cos (Teardrop.X θR) ≤ 0.6292 := by
    have h1 := cos_le_quartic (x := (0.9 : ℝ)) (by norm_num [abs_of_pos])
    have h2 := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hX
    norm_num at h1; linarith
  have hcX0 := hA.cos_X_nonneg
  have hAu : Teardrop.sigmaHat θR * cos (Teardrop.X θR) ≤ 1.8331 * 0.6292 :=
    mul_le_mul hσ.2.le hcX hcX0 (by norm_num)
  have hA0 : 0 ≤ Teardrop.sigmaHat θR * cos (Teardrop.X θR) :=
    mul_nonneg (by linarith) hcX0
  unfold Tarea
  rw [hcos, hsin, hγ]
  have e1 : 0.5 < arccos (4 / 5) / (2 + -(4 / 5)) := by
    rw [lt_div_iff₀ (by norm_num)]; linarith
  have hD : 0 < 4 * (3 / 5) * (2 + -(4 / 5)) * (Teardrop.sigmaHat θR * cos (Teardrop.X θR) +
      (2 + -(4 / 5)) * sin (Teardrop.X θR)) := by
    have : 0 < sin (Teardrop.X θR) := by linarith
    positivity
  have e2 : 1.55 < ((2 + -(4 / 5)) * (1 - 2 * -(4 / 5)) * Teardrop.sigmaHat θR *
        cos (Teardrop.X θR) + (4 - 4 * -(4 / 5) - (-(4 / 5)) ^ 2 - 2 * (-(4 / 5)) ^ 3) *
        sin (Teardrop.X θR)) /
      (4 * (3 / 5) * (2 + -(4 / 5)) * (Teardrop.sigmaHat θR * cos (Teardrop.X θR) +
        (2 + -(4 / 5)) * sin (Teardrop.X θR))) := by
    rw [lt_div_iff₀ hD]
    have : (2 + -(4 / 5)) * (1 - 2 * -(4 / 5)) * Teardrop.sigmaHat θR * cos (Teardrop.X θR) =
        (2 + -(4 / 5)) * (1 - 2 * -(4 / 5)) * (Teardrop.sigmaHat θR * cos (Teardrop.X θR)) := by
      ring
    rw [this]
    nlinarith
  linarith

/-! ## The crossing -/

/-- **Theorem 13.6.1(e)** (monotonicity part): the three-phase area `G₃(θ)`, the value of (13.4)
at the matching root of Theorem 13.6.1(a), is strictly decreasing on `I₃`. The paper derives it
from Lemma 15.3.1 (`G₃' = -s ∫ F G < 0`). Open obligation. -/
def G3StrictAnti : Prop := StrictAntiOn G3 threePhaseRange

lemma thetaCSpec_iff {x : ℝ} : ThetaCSpec x ↔ x ∈ threePhaseRange ∧ G3 x = Tarea x := by
  constructor
  · rintro ⟨hx, t₁, hs, ha⟩
    obtain ⟨h1, h2, -, -⟩ := mem_range_bounds hx
    have := (threePhase_existsUnique x hx).unique hs (threePhaseAngle_spec h1 h2)
    refine ⟨hx, ?_⟩
    unfold G3
    rw [← this]
    exact ha
  · rintro ⟨hx, hG⟩
    obtain ⟨h1, h2, -, -⟩ := mem_range_bounds hx
    exact ⟨hx, _, threePhaseAngle_spec h1 h2, hG⟩

lemma θ₀_mem : 2 * π / 3 ∈ threePhaseRange := ⟨arccos_third_lt.le, two_pi_div_three_lt.le⟩

lemma θR_mem : arccos (-(4 / 5)) ∈ threePhaseRange := ⟨arccos_le_arccos (by norm_num), le_rfl⟩

/-- `G₃ - T` is strictly decreasing on `I₃` (first part of Theorem 13.6.5(b)), from
Theorem 13.6.1(e) and Lemma 14.3.2. -/
lemma gap_strictAntiOn (hG : G3StrictAnti) :
    StrictAntiOn (fun x => G3 x - Tarea x) threePhaseRange := fun a ha b hb hab => by
  have h1 := hG ha hb hab
  have h2 := Monotonicity.Tarea_strictMonoOn_threePhaseRange ha hb hab
  simp only; linarith

lemma gap_θ₀_pos : 0 < G3 (2 * π / 3) - Tarea (2 * π / 3) := by
  linarith [G3_θ₀_bounds.1, Tarea_θ₀_lt]

lemma gap_θR_neg (hG : G3StrictAnti) : G3 (arccos (-(4 / 5))) - Tarea (arccos (-(4 / 5))) < 0 := by
  have := hG θ₀_mem θR_mem two_pi_div_three_lt
  linarith [G3_θ₀_bounds.2, Tarea_θR_gt]

end ThreePhaseMatch

open ThreePhaseMatch

/-- **Theorem 13.6.5(b)**, the spec field `ObtuseParameters.crossingUnique`: `G₃ - T` has
exactly one zero `θc` in `I₃`, given Theorem 13.6.1(e). -/
theorem thetaC_existsUnique (hG : G3StrictAnti) : ∃! x, ThetaCSpec x := by
  have hle : 2 * π / 3 ≤ arccos (-(4 / 5)) := two_pi_div_three_lt.le
  have hsub : Icc (2 * π / 3) (arccos (-(4 / 5))) ⊆ Ioo (π / 2) π := fun x hx =>
    ⟨lt_of_lt_of_le two_pi_div_three_mem.1 hx.1, lt_of_le_of_lt hx.2 (mem_range_bounds θR_mem).2.1⟩
  have hcont : ContinuousOn (fun x => G3 x - Tarea x) (Icc (2 * π / 3) (arccos (-(4 / 5)))) :=
    (continuousOn_G3.sub continuousOn_Tarea).mono hsub
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hle hcont
    ⟨(gap_θR_neg hG).le, gap_θ₀_pos.le⟩
  have hxm : x ∈ threePhaseRange := ⟨θ₀_mem.1.trans hx.1, hx.2⟩
  refine ⟨x, thetaCSpec_iff.2 ⟨hxm, by simp only at hx0; linarith⟩, fun y hy => ?_⟩
  obtain ⟨hym, hy0⟩ := thetaCSpec_iff.1 hy
  refine (gap_strictAntiOn hG).injOn hym hxm ?_
  simp only at hx0 ⊢
  linarith

lemma thetaCSpec_θc' (hG : G3StrictAnti) : ThetaCSpec θc :=
  Classical.epsilon_spec (thetaC_existsUnique hG).exists

lemma θc_mem (hG : G3StrictAnti) : θc ∈ threePhaseRange := (thetaCSpec_θc' hG).1

/-- At the crossing angle the three-phase area equals the teardrop area. -/
lemma G3_θc (hG : G3StrictAnti) : G3 θc = Tarea θc := (thetaCSpec_iff.1 (thetaCSpec_θc' hG)).2

/-- `2π/3 < θc` (a weak form of the bound `3π/4 < θc` in (15.27)). -/
theorem two_pi_div_three_lt_θc (hG : G3StrictAnti) : 2 * π / 3 < θc := by
  by_contra hle
  push Not at hle
  have h0 := G3_θc hG
  rcases hle.lt_or_eq with hlt | heq
  · have := gap_strictAntiOn hG (θc_mem hG) θ₀_mem hlt
    simp only at this
    linarith [gap_θ₀_pos]
  · rw [heq] at h0
    linarith [gap_θ₀_pos]

/-- `θ₂ < θc` (part of `ObtuseParameters.order`). -/
theorem θ₂_lt_θc' (hG : G3StrictAnti) : θ₂ < θc :=
  θ₂_bounds.2.trans (two_pi_div_three_lt_θc hG)

/-- `θc < π` (part of `ObtuseParameters.order`). -/
theorem θc_lt_pi' (hG : G3StrictAnti) : θc < π := (mem_range_bounds (θc_mem hG)).2.1

/-- The three-phase branch of Corollary 22.2.1: given Theorem 13.6.1(e), the optimal area is
strictly decreasing on `[θ₂, θc]`, from `ObtuseBounds.three`. -/
theorem hG3_of (hG : G3StrictAnti) (bo : ObtuseBounds) :
    StrictAntiOn sofaConstant (Icc θ₂ θc) := by
  intro a ha b hb hab
  have hc := θc_mem hG
  have ha' : a ∈ threePhaseRange := ⟨θ₂_mem.1.trans ha.1, ha.2.trans hc.2⟩
  have hb' : b ∈ threePhaseRange := ⟨θ₂_mem.1.trans hb.1, hb.2.trans hc.2⟩
  obtain ⟨ha1, ha2, -, -⟩ := mem_range_bounds ha'
  obtain ⟨hb1, hb2, -, -⟩ := mem_range_bounds hb'
  obtain ⟨hc1, hc2, -, -⟩ := mem_range_bounds hc
  obtain ⟨-, va, sa⟩ := bo.three a _ ha.1 ha.2 (threePhaseAngle_spec ha1 ha2)
  obtain ⟨-, vb, sb⟩ := bo.three b _ hb.1 hb.2 (threePhaseAngle_spec hb1 hb2)
  rw [sa, sb, va, vb]
  have hab' := hG ha' hb' hab
  have hbc : G3 θc ≤ G3 b := hG.antitoneOn hb' hc hb.2
  have hT := Monotonicity.Tarea_pos hc1.le hc2
  rw [G3_θc hG] at hbc
  rw [ENNReal.ofReal_lt_ofReal_iff (by unfold G3 at hab' hbc; linarith)]
  exact hab'

end AngledSofa
