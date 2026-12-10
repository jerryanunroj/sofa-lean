import SofaProof.ThreePhase.ThetaC

/-!
# The three-phase area decreases: Theorem 13.6.1(e) (Lemma 15.3.1)
-/

noncomputable section

namespace AngledSofa

open Real Set Filter Topology Asymptotics

namespace ThreePhaseMatch

/-! ## A one-dimensional implicit function lemma -/

lemma implicit_estimate {P Pt : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {θ₀ : ℝ}
    (hg : ContinuousAt g θ₀)
    (hPt : ∀ᶠ p in 𝓝 (θ₀, g θ₀), HasDerivAt (P p.1) (Pt p.1 p.2) p.2)
    (hc : ContinuousAt (fun p : ℝ × ℝ => Pt p.1 p.2) (θ₀, g θ₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, |P θ (g θ) - P θ (g θ₀) - Pt θ₀ (g θ₀) * (g θ - g θ₀)| ≤
      ε * |g θ - g θ₀| := by
  have h1 : ∀ᶠ p in 𝓝 (θ₀, g θ₀), |Pt p.1 p.2 - Pt θ₀ (g θ₀)| ≤ ε := by
    have := hc.eventually (Metric.closedBall_mem_nhds (Pt θ₀ (g θ₀)) hε)
    filter_upwards [this] with p hp
    simpa [Metric.mem_closedBall, Real.dist_eq] using hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hPt.and h1)
  have hgδ : ∀ᶠ θ in 𝓝 θ₀, dist (g θ) (g θ₀) < δ :=
    hg.eventually (Metric.ball_mem_nhds (g θ₀) hδ)
  have hθδ : ∀ᶠ θ in 𝓝 θ₀, dist θ θ₀ < δ := Metric.ball_mem_nhds θ₀ hδ
  filter_upwards [hgδ, hθδ] with θ hgθ hθ
  have key : ∀ t ∈ Metric.ball (g θ₀) δ,
      HasDerivWithinAt (fun t => P θ t - Pt θ₀ (g θ₀) * t)
        (Pt θ t - Pt θ₀ (g θ₀)) (Metric.ball (g θ₀) δ) t ∧
      ‖Pt θ t - Pt θ₀ (g θ₀)‖ ≤ ε := by
    intro t ht
    have hp : dist (θ, t) (θ₀, g θ₀) < δ := by
      rw [Prod.dist_eq]; exact max_lt hθ ht
    obtain ⟨hd, hb⟩ := hball hp
    refine ⟨?_, by simpa [Real.norm_eq_abs] using hb⟩
    have := hd.sub ((hasDerivAt_id' t).const_mul (Pt θ₀ (g θ₀)))
    exact (this.congr_deriv (by ring)).hasDerivWithinAt
  have := (convex_ball (g θ₀) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (key t ht).1) (fun t ht => (key t ht).2) (Metric.mem_ball_self hδ)
    (Metric.mem_ball.2 hgθ)
  simp only [Real.norm_eq_abs] at this
  calc |P θ (g θ) - P θ (g θ₀) - Pt θ₀ (g θ₀) * (g θ - g θ₀)|
      = |P θ (g θ) - Pt θ₀ (g θ₀) * g θ - (P θ (g θ₀) - Pt θ₀ (g θ₀) * g θ₀)| := by ring_nf
    _ ≤ ε * |g θ - g θ₀| := this

/-- A one-dimensional implicit function theorem: if `P θ (g θ) = 0` near `θ₀`, `g` is continuous
at `θ₀`, `P` has a partial derivative in `θ` at `(θ₀, g θ₀)` and a partial derivative in `t` that is
jointly continuous and nonzero there, then `g` is differentiable at `θ₀`. -/
lemma implicit_hasDerivAt {P Pt : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {θ₀ b : ℝ}
    (hg : ContinuousAt g θ₀) (hz : ∀ᶠ θ in 𝓝 θ₀, P θ (g θ) = 0)
    (hθ : HasDerivAt (fun θ => P θ (g θ₀)) b θ₀)
    (hPt : ∀ᶠ p in 𝓝 (θ₀, g θ₀), HasDerivAt (P p.1) (Pt p.1 p.2) p.2)
    (hc : ContinuousAt (fun p : ℝ × ℝ => Pt p.1 p.2) (θ₀, g θ₀))
    (hne : Pt θ₀ (g θ₀) ≠ 0) :
    HasDerivAt g (-b / Pt θ₀ (g θ₀)) θ₀ := by
  set a := Pt θ₀ (g θ₀) with ha
  have hP0 : P θ₀ (g θ₀) = 0 := hz.self_of_nhds
  have hθ' := (hasDerivAt_iff_isLittleO.1 hθ)
  have ha0 : 0 < |a| := abs_pos.2 hne
  -- the combined estimate
  have comb : ∀ ε > 0, ∀ c > 0, ∀ᶠ θ in 𝓝 θ₀,
      |a * (g θ - g θ₀) + b * (θ - θ₀)| ≤ c * |θ - θ₀| + ε * |g θ - g θ₀| := by
    intro ε hε c hc'
    have h1 := implicit_estimate hg hPt hc hε
    have h2 := (isLittleO_iff.1 hθ') hc'
    filter_upwards [h1, h2, hz] with θ h1 h2 h3
    simp only [Real.norm_eq_abs, smul_eq_mul, hP0, sub_zero] at h2
    rw [h3] at h1
    calc |a * (g θ - g θ₀) + b * (θ - θ₀)|
        = |-(P θ (g θ₀) - (θ - θ₀) * b) - (0 - P θ (g θ₀) - a * (g θ - g θ₀))| := by ring_nf
      _ ≤ |P θ (g θ₀) - (θ - θ₀) * b| + |0 - P θ (g θ₀) - a * (g θ - g θ₀)| := by
          rw [← abs_neg (P θ (g θ₀) - (θ - θ₀) * b)]; exact abs_sub _ _
      _ ≤ c * |θ - θ₀| + ε * |g θ - g θ₀| := add_le_add h2 h1
  -- a Lipschitz bound
  set L := 1 + 2 * |b| / |a| with hL
  have hL0 : 0 ≤ L := by positivity
  have lip : ∀ᶠ θ in 𝓝 θ₀, |g θ - g θ₀| ≤ L * |θ - θ₀| := by
    filter_upwards [comb (|a| / 2) (by positivity) (|a| / 2) (by positivity)] with θ hθ
    have e1 : |a| * |g θ - g θ₀| ≤ |a * (g θ - g θ₀) + b * (θ - θ₀)| + |b| * |θ - θ₀| := by
      rw [← abs_mul, ← abs_mul]
      calc |a * (g θ - g θ₀)| = |(a * (g θ - g θ₀) + b * (θ - θ₀)) - b * (θ - θ₀)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have e2 : |a| / 2 * |g θ - g θ₀| ≤ (|a| / 2 + |b|) * |θ - θ₀| := by nlinarith
    rw [hL]
    have : L * |θ - θ₀| = (|a| / 2 + |b|) * |θ - θ₀| / (|a| / 2) := by
      rw [hL]; field_simp
    rw [← hL, this, le_div_iff₀ (by positivity)]
    linarith
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc'
  have hε : 0 < c * |a| / (L + 1) := by positivity
  filter_upwards [comb _ hε _ hε, lip] with θ h1 h2
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have e3 : |a * (g θ - g θ₀) + b * (θ - θ₀)| ≤ c * |a| * |θ - θ₀| := by
    have : c * |a| / (L + 1) * |g θ - g θ₀| ≤ c * |a| / (L + 1) * (L * |θ - θ₀|) :=
      mul_le_mul_of_nonneg_left h2 hε.le
    have e4 : c * |a| / (L + 1) * |θ - θ₀| + c * |a| / (L + 1) * (L * |θ - θ₀|) =
        c * |a| * |θ - θ₀| := by field_simp; ring
    linarith
  have e5 : g θ - g θ₀ - (θ - θ₀) * (-b / a) = (a * (g θ - g θ₀) + b * (θ - θ₀)) / a := by
    field_simp; ring
  rw [e5, abs_div, div_le_iff₀ ha0]
  linarith

/-! ## Dependence of `C₀` and `S₁` on the angle -/

/-- `dκ₃²/dθ = -3c/(2s³)`. -/
def dK (θ : ℝ) : ℝ := -(3 * cos θ) / (2 * sin θ ^ 3)

lemma hasDerivAt_kappa3Sq {θ : ℝ} (hs : sin θ ≠ 0) : HasDerivAt kappa3Sq (dK θ) θ := by
  have h1 : HasDerivAt (fun x => 4 * cos x ^ 2 - 1) (4 * (2 * cos θ * -sin θ)) θ := by
    have := ((hasDerivAt_cos θ).pow 2).const_mul 4 |>.sub_const 1
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x => 4 * sin x ^ 2) (4 * (2 * sin θ * cos θ)) θ := by
    have := ((hasDerivAt_sin θ).pow 2).const_mul 4
    exact this.congr_deriv (by ring)
  have h3 : (4 * sin θ ^ 2) ≠ 0 := by positivity
  have := h1.div h2 h3
  refine this.congr_deriv ?_
  unfold dK
  have hsc := sin_sq_add_cos_sq θ
  field_simp
  linear_combination (-16 * cos θ) * hsc

lemma continuousAt_kappa3Sq {θ : ℝ} (hs : sin θ ≠ 0) : ContinuousAt kappa3Sq θ :=
  (hasDerivAt_kappa3Sq hs).continuousAt

lemma hasDerivAt_C₀_curve {ξ : ℝ → ℝ} {θ ξ' : ℝ} (hs : sin θ ≠ 0) (hK : kappa3Sq θ ≠ 0)
    (hξ : HasDerivAt ξ ξ' θ) :
    HasDerivAt (fun x => C₀ x (ξ x))
      (ξ θ * S₁ θ (ξ θ) / 2 * dK θ + kappa3Sq θ * S₁ θ (ξ θ) * ξ') θ := by
  have hKd := hasDerivAt_kappa3Sq hs
  rcases lt_or_gt_of_ne hK with hneg | hpos
  · have hev : ∀ᶠ x in 𝓝 θ, kappa3Sq x < 0 :=
      (continuousAt_kappa3Sq hs).eventually (gt_mem_nhds hneg)
    have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
    have hsq := (hKd.neg.sqrt (by linarith : -kappa3Sq θ ≠ 0))
    have H := (hsq.mul hξ).cos
    have heq : (fun x => C₀ x (ξ x)) =ᶠ[𝓝 θ] fun x => cos (sqrt (-kappa3Sq x) * ξ x) := by
      filter_upwards [hev] with x hx
      rw [C₀_of_neg hx]
    refine (H.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply]
    rw [S₁_of_neg hneg]
    have h2 : sqrt (-kappa3Sq θ) ^ 2 = -kappa3Sq θ := sq_sqrt (by linarith)
    field_simp
    linear_combination (-2 * sin (sqrt (-kappa3Sq θ) * ξ θ) * ξ') * h2
  · have hev : ∀ᶠ x in 𝓝 θ, 0 < kappa3Sq x :=
      (continuousAt_kappa3Sq hs).eventually (lt_mem_nhds hpos)
    have hk : 0 < sqrt (kappa3Sq θ) := sqrt_pos.2 hpos
    have hsq := (hKd.sqrt hpos.ne')
    have H := (hsq.mul hξ).cosh
    have heq : (fun x => C₀ x (ξ x)) =ᶠ[𝓝 θ] fun x => cosh (sqrt (kappa3Sq x) * ξ x) := by
      filter_upwards [hev] with x hx
      rw [C₀_of_nonneg hx.le]
    refine (H.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [S₁_of_pos hpos]
    have h2 : sqrt (kappa3Sq θ) ^ 2 = kappa3Sq θ := sq_sqrt hpos.le
    field_simp
    linear_combination (2 * sinh (sqrt (kappa3Sq θ) * ξ θ) * ξ') * h2

lemma hasDerivAt_S₁_curve {ξ : ℝ → ℝ} {θ ξ' : ℝ} (hs : sin θ ≠ 0) (hK : kappa3Sq θ ≠ 0)
    (hξ : HasDerivAt ξ ξ' θ) :
    HasDerivAt (fun x => S₁ x (ξ x))
      ((ξ θ * C₀ θ (ξ θ) - S₁ θ (ξ θ)) / (2 * kappa3Sq θ) * dK θ + C₀ θ (ξ θ) * ξ') θ := by
  have hKd := hasDerivAt_kappa3Sq hs
  rcases lt_or_gt_of_ne hK with hneg | hpos
  · have hev : ∀ᶠ x in 𝓝 θ, kappa3Sq x < 0 :=
      (continuousAt_kappa3Sq hs).eventually (gt_mem_nhds hneg)
    have hk : 0 < sqrt (-kappa3Sq θ) := sqrt_pos.2 (by linarith)
    have hsq := (hKd.neg.sqrt (by linarith : -kappa3Sq θ ≠ 0))
    have H := ((hsq.mul hξ).sin).div hsq hk.ne'
    have heq : (fun x => S₁ x (ξ x)) =ᶠ[𝓝 θ]
        fun x => sin (sqrt (-kappa3Sq x) * ξ x) / sqrt (-kappa3Sq x) := by
      filter_upwards [hev] with x hx
      rw [S₁_of_neg hx]
    refine (H.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply]
    rw [S₁_of_neg hneg, C₀_of_neg hneg]
    have h2 : sqrt (-kappa3Sq θ) ^ 2 = -kappa3Sq θ := sq_sqrt (by linarith)
    field_simp
    linear_combination (dK θ * sin (sqrt (-kappa3Sq θ) * ξ θ) -
      sqrt (-kappa3Sq θ) * cos (sqrt (-kappa3Sq θ) * ξ θ) * ξ θ * dK θ) * h2
  · have hev : ∀ᶠ x in 𝓝 θ, 0 < kappa3Sq x :=
      (continuousAt_kappa3Sq hs).eventually (lt_mem_nhds hpos)
    have hk : 0 < sqrt (kappa3Sq θ) := sqrt_pos.2 hpos
    have hsq := (hKd.sqrt hpos.ne')
    have H := ((hsq.mul hξ).sinh).div hsq hk.ne'
    have heq : (fun x => S₁ x (ξ x)) =ᶠ[𝓝 θ]
        fun x => sinh (sqrt (kappa3Sq x) * ξ x) / sqrt (kappa3Sq x) := by
      filter_upwards [hev] with x hx
      rw [S₁_of_pos hx]
    refine (H.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [S₁_of_pos hpos, C₀_of_nonneg hpos.le]
    have h2 : sqrt (kappa3Sq θ) ^ 2 = kappa3Sq θ := sq_sqrt hpos.le
    field_simp
    linear_combination (dK θ * sinh (sqrt (kappa3Sq θ) * ξ θ) -
      sqrt (kappa3Sq θ) * cosh (sqrt (kappa3Sq θ) * ξ θ) * ξ θ * dK θ) * h2

/-! ## The matching root depends differentiably on the angle -/

/-- The partial derivative of the matching residual `Pm` in the angle. -/
def PmTheta (θ t : ℝ) : ℝ :=
  let ξ := θ / 2 - t
  let C := C₀ θ ξ
  let S := S₁ θ ξ
  let C' := ξ * S / 2 * dK θ + kappa3Sq θ * S * (1 / 2)
  let S' := (ξ * C - S) / (2 * kappa3Sq θ) * dK θ + C * (1 / 2)
  (sin θ * cos t - cos θ * sin t) * (sin θ * C + dd θ * S) +
    (bb θ * cos t - 1 / 2 - sin θ * sin t) * (cos θ * C + sin θ * C' + sin θ * S + dd θ * S') -
    (cos θ * sin t * S + sin θ * sin t * S')

lemma hasDerivAt_Pm_theta {θ t : ℝ} (hs : sin θ ≠ 0) (hK : kappa3Sq θ ≠ 0) :
    HasDerivAt (fun x => Pm x t) (PmTheta θ t) θ := by
  have hξ : HasDerivAt (fun x : ℝ => x / 2 - t) (1 / 2) θ :=
    ((hasDerivAt_id' θ).div_const 2).sub_const t
  have hC := hasDerivAt_C₀_curve hs hK hξ
  have hS := hasDerivAt_S₁_curve hs hK hξ
  have hbb : HasDerivAt (fun x => bb x * cos t - 1 / 2 - sin x * sin t)
      (sin θ * cos t - cos θ * sin t) θ := by
    unfold bb
    have := ((((hasDerivAt_cos θ).const_sub (1 / 2)).mul_const (cos t)).sub_const (1 / 2)).sub
      ((hasDerivAt_sin θ).mul_const (sin t))
    exact this.congr_deriv (by ring)
  have hdd : HasDerivAt dd (sin θ) θ := by
    unfold dd
    have := (hasDerivAt_cos θ).neg.sub_const (1 / 2)
    exact this.congr_deriv (by ring)
  have hDm : HasDerivAt (fun x => Dm x (x / 2 - t))
      (cos θ * C₀ θ (θ / 2 - t) + sin θ * (( θ / 2 - t) * S₁ θ (θ / 2 - t) / 2 * dK θ +
        kappa3Sq θ * S₁ θ (θ / 2 - t) * (1 / 2)) + sin θ * S₁ θ (θ / 2 - t) +
        dd θ * (((θ / 2 - t) * C₀ θ (θ / 2 - t) - S₁ θ (θ / 2 - t)) / (2 * kappa3Sq θ) * dK θ +
          C₀ θ (θ / 2 - t) * (1 / 2))) θ := by
    unfold Dm
    have := ((hasDerivAt_sin θ).mul hC).add (hdd.mul hS)
    exact this.congr_deriv (by ring)
  unfold Pm
  have := (hbb.mul hDm).sub (((hasDerivAt_sin θ).mul_const (sin t)).mul hS)
  refine this.congr_deriv ?_
  simp only [PmTheta, Dm]

/-- Promote continuity on `Obt × ℝ` to continuity at a point of `ℝ × ℝ`. -/
lemma continuousAt_of_obt {f : ℝ → ℝ → ℝ} (hf : Continuous fun q : Obt × ℝ => f (q.1 : ℝ) q.2)
    {θ₀ t₀ : ℝ} (h : θ₀ ∈ Ioo (π / 2) π) :
    ContinuousAt (fun p : ℝ × ℝ => f p.1 p.2) (θ₀, t₀) := by
  have hU : IsOpen (Ioo (π / 2) π ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds ⟨h, mem_univ _⟩))
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : Continuous fun p : (Ioo (π / 2) π ×ˢ (univ : Set ℝ)) =>
      ((⟨(p : ℝ × ℝ).1, p.2.1⟩ : Obt), (p : ℝ × ℝ).2) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hf.comp hm

lemma continuous_C₀_shift_obt : Continuous fun q : Obt × ℝ => C₀ (q.1 : ℝ) ((q.1 : ℝ) / 2 - q.2) := by
  have h := continuous_C₀_obt.comp (continuous_fst.prodMk
    (((continuous_subtype_val.comp continuous_fst).div_const 2).sub continuous_snd))
  exact h

lemma continuous_S₁_shift_obt : Continuous fun q : Obt × ℝ => S₁ (q.1 : ℝ) ((q.1 : ℝ) / 2 - q.2) := by
  have h := continuous_S₁_obt₂.comp (continuous_fst.prodMk
    (((continuous_subtype_val.comp continuous_fst).div_const 2).sub continuous_snd))
  exact h

lemma continuous_Pd_obt : Continuous fun q : Obt × ℝ => Pd (q.1 : ℝ) q.2 := by
  have hC := continuous_C₀_shift_obt
  have hS := continuous_S₁_shift_obt
  have hK : Continuous fun q : Obt × ℝ => kappa3Sq (q.1 : ℝ) :=
    continuous_kappa3Sq_obt.comp continuous_fst
  have hx : Continuous fun q : Obt × ℝ => ((q.1 : Obt) : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous fun q : Obt × ℝ => q.2 := continuous_snd
  have hs := continuous_sin.comp hx
  have hc := continuous_cos.comp hx
  have hst := continuous_sin.comp ht
  have hct := continuous_cos.comp ht
  have hbb : Continuous fun q : Obt × ℝ => bb (q.1 : ℝ) := continuous_const.sub hc
  have hdd : Continuous fun q : Obt × ℝ => dd (q.1 : ℝ) := hc.neg.sub continuous_const
  unfold Pd Dm
  exact (((((hbb.neg.mul hst).sub (hs.mul hct)).mul ((hs.mul hC).add (hdd.mul hS))).sub
    ((((hbb.mul hct).sub continuous_const).sub (hs.mul hst)).mul
      (((hs.mul hK).mul hS).add (hdd.mul hC)))).sub ((hs.mul hct).mul hS)).add
    ((hs.mul hst).mul hC)

lemma continuousAt_threePhaseAngle {θ : ℝ} (h : θ ∈ Ioo (π / 2) π) :
    ContinuousAt threePhaseAngle θ := by
  have : ContinuousOn threePhaseAngle (Ioo (π / 2) π) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_threePhaseAngle_obt
  exact this.continuousAt (isOpen_Ioo.mem_nhds h)

/-- The matching root `t₁(θ)` is differentiable where `κ₃² ≠ 0` (Theorem 13.6.1(a): the zero is
simple). -/
lemma hasDerivAt_threePhaseAngle {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
    (hK : kappa3Sq θ ≠ 0) :
    HasDerivAt threePhaseAngle
      (-PmTheta θ (threePhaseAngle θ) / Pd θ (threePhaseAngle θ)) θ := by
  have hmem : θ ∈ Ioo (π / 2) π := ⟨hθ1, hθ2⟩
  have hs := (sin_pos' hθ1 hθ2).ne'
  have hspec := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  refine implicit_hasDerivAt (P := Pm) (Pt := Pd) (continuousAt_threePhaseAngle hmem) ?_
    (hasDerivAt_Pm_theta hs hK) (Eventually.of_forall fun p => hasDerivAt_Pm p.1 p.2)
    (continuousAt_of_obt (f := Pd) continuous_Pd_obt hmem)
    (Pd_neg_of_zero hθ1 hθ2 hspec.1 hspec.2).ne
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
  exact ((spec_iff hx.1 hx.2).1 (threePhaseAngle_spec hx.1 hx.2)).2

/-! ## The middle arm at the matching root -/

lemma hasDerivAt_C₂ (θ ξ : ℝ) : HasDerivAt (C₂ θ) (S₁ θ ξ) ξ :=
  ((continuous_S₁ θ).integral_hasStrictDerivAt 0 ξ).hasDerivAt

lemma kappa3Sq_mul_C₂ (θ ξ : ℝ) : kappa3Sq θ * C₂ θ ξ = C₀ θ ξ - 1 := by
  have hd : ∀ x, HasDerivAt (fun x => kappa3Sq θ * C₂ θ x - C₀ θ x + 1) 0 x := by
    intro x
    have := (((hasDerivAt_C₂ θ x).const_mul (kappa3Sq θ)).sub (hasDerivAt_C₀ θ x)).add_const 1
    exact this.congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) ξ 0
  have h0 : C₂ θ 0 = 0 := by simp [C₂]
  simp only [h0, C₀_zero, mul_zero] at hc
  linarith

lemma C₀_neg' (θ ξ : ℝ) : C₀ θ (-ξ) = C₀ θ ξ := by
  unfold C₀; split_ifs <;> simp [mul_neg, cosh_neg, cos_neg]

lemma S₁_neg' (θ ξ : ℝ) : S₁ θ (-ξ) = -S₁ θ ξ := by
  rcases lt_trichotomy (kappa3Sq θ) 0 with h | h | h
  · rw [S₁_of_neg h, S₁_of_neg h, mul_neg, sin_neg, neg_div]
  · rw [S₁_of_eq_zero h, S₁_of_eq_zero h]
  · rw [S₁_of_pos h, S₁_of_pos h, mul_neg, sinh_neg, neg_div]

/-- The normalized speed excess `G₁ = U - 1` at a trial switch `t`. -/
def G1 (θ t : ℝ) : ℝ := (bb θ * cos t - 1 / 2 - sin θ * sin t) / (sin θ * sin t)

/-- The normalized middle arm `F = (f - τ)/s` at the matching root, as a function of the local
time `ξ = t - θ/2`: `F(ξ) = (D(h) - D(-ξ)) / (2 d D(h))`. -/
def Fc (θ ξ : ℝ) : ℝ :=
  1 / (2 * dd θ) - sin θ * C₀ θ ξ / (2 * dd θ * Dm θ (hc θ)) + S₁ θ ξ / (2 * Dm θ (hc θ))

section Match

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma hc_pos : 0 < hc θ := by
  obtain ⟨⟨_, h2⟩, _⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  unfold hc; linarith

lemma hc_lt : hc θ < θ / 2 := by
  obtain ⟨⟨h1, _⟩, _⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  unfold hc; linarith

lemma Dm_hc_pos : 0 < Dm θ (hc θ) :=
  Dm_pos hθ1 hθ2 ⟨(hc_pos hθ1 hθ2).le, (hc_lt hθ1 hθ2).le⟩

lemma sin_t₁_pos : 0 < sin (threePhaseAngle θ) := by
  obtain ⟨⟨h1, h2⟩, _⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  exact sin_pos_of_pos_of_lt_pi h1 (by linarith)

/-- The matching equation: `S₁(h) = G₁ D(h)`. -/
lemma S₁_hc : S₁ θ (hc θ) = G1 θ (threePhaseAngle θ) * Dm θ (hc θ) := by
  have hz := ((spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)).2
  have hs := sin_pos' hθ1 hθ2
  have hσ := sin_t₁_pos hθ1 hθ2
  unfold Pm at hz
  unfold G1
  rw [show θ / 2 - threePhaseAngle θ = hc θ from rfl] at hz
  field_simp
  linarith

lemma C₀_hc : sin θ * C₀ θ (hc θ) = (1 - dd θ * G1 θ (threePhaseAngle θ)) * Dm θ (hc θ) := by
  have := S₁_hc hθ1 hθ2
  unfold Dm at this ⊢
  linear_combination (-(dd θ)) * this

lemma tan_half_eq : tan (θ / 2) = sin θ / (1 + cos θ) := by
  have h := tan_half_mul' hθ1 hθ2
  have hc := one_add_cos_pos hθ1 hθ2
  field_simp; linarith

lemma K_tan_add_K₀ : kappa3Sq θ * tan (θ / 2) + K₀ θ = (cos θ - 1 / 2) / (2 * sin θ) := by
  have hs := sin_pos' hθ1 hθ2
  have hc := one_add_cos_pos hθ1 hθ2
  have hcs := sin_sq_add_cos_sq θ
  rw [tan_half_eq hθ1 hθ2]
  unfold kappa3Sq K₀
  field_simp
  linear_combination (8 * cos θ ^ 2 - 4 * cos θ) * hcs

lemma P2c_eq : P2c θ = tan (θ / 2) + sin θ * S₁ θ (hc θ) / (2 * Dm θ (hc θ)) := by
  have hs := sin_pos' hθ1 hθ2
  have hσ := sin_t₁_pos hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hg := gI_lam3 hσ.ne' hs.ne' (one_add_cos_pos hθ1 hθ2).ne' (tan_half_mul' hθ1 hθ2)
  rw [S₁_hc hθ1 hθ2]
  unfold P2c G1
  field_simp
  linear_combination (2 : ℝ) * hg

lemma C₀_hc_pos : 0 < C₀ θ (hc θ) :=
  C₀_pos_small hθ1 hθ2 (hc_pos hθ1 hθ2).le (by linarith [hc_lt hθ1 hθ2])

lemma dd_ne (hK : kappa3Sq θ ≠ 0) : dd θ ≠ 0 := by
  intro h
  apply hK
  have := kappa3Sq_mul θ (sin_pos' hθ1 hθ2).ne'
  have hc : cos θ = -(1 / 2) := by unfold dd at h; linarith
  have hs := (sin_pos' hθ1 hθ2)
  rw [hc] at this
  have : kappa3Sq θ * sin θ ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (by positivity)

/-- At the matching root the middle arm is `τ + s F(t - θ/2)`. -/
lemma coreIntegrand_Fc (hK : kappa3Sq θ ≠ 0) (t : ℝ) :
    coreIntegrand θ (threePhaseAngle θ) t = (1 + Fc θ (t - θ / 2)) / 2 * (1 + cos t) := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hC := C₀_hc_pos hθ1 hθ2
  have hd := dd_ne hθ1 hθ2 hK
  have hc1 := one_add_cos_pos hθ1 hθ2
  have hc5 : cos θ - 1 / 2 ≠ 0 := by have := cos_neg' hθ1 hθ2; intro h; linarith
  have hcs := sin_sq_add_cos_sq θ
  have hC2 : ∀ ξ, C₂ θ ξ = (C₀ θ ξ - 1) / kappa3Sq θ := fun ξ => by
    rw [eq_div_iff hK, mul_comm, kappa3Sq_mul_C₂]
  have eK0 : K₀ θ = (cos θ - 1 / 2) / (2 * sin θ) - kappa3Sq θ * tan (θ / 2) := by
    linarith [K_tan_add_K₀ hθ1 hθ2]
  have eK : kappa3Sq θ = (cos θ ^ 2 - 1 / 4) / sin θ ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact kappa3Sq_mul θ hs.ne'
  have eC : C₀ θ (hc θ) = (Dm θ (hc θ) - dd θ * S₁ θ (hc θ)) / sin θ := by
    unfold Dm; field_simp; ring
  have key : (pcoef θ + Dcoef θ * C₂ θ (t - θ / 2) + Ecoef θ * S₁ θ (t - θ / 2) - tan (θ / 2)) /
      sin θ = Fc θ (t - θ / 2) := by
    unfold pcoef Ecoef Dcoef Fc
    rw [P2c_eq hθ1 hθ2, hC2, hC2, eK0, tan_half_eq hθ1 hθ2]
    have hKne := hK
    rw [eK] at hKne ⊢
    rw [eC]
    have hC' := hC
    rw [eC] at hC'
    have hDne := hD.ne'
    have hsne := hs.ne'
    have hc1ne := hc1.ne'
    unfold dd at hd hC' ⊢
    have h4 : 4 * cos θ ^ 2 - 1 ≠ 0 := by
      intro h; apply hKne; rw [show cos θ ^ 2 - 1 / 4 = (4 * cos θ ^ 2 - 1) / 4 by ring, h]; simp
    have h5 : 2 * Dm θ (hc θ) + (2 * cos θ + 1) * S₁ θ (hc θ) ≠ 0 := by
      have : 0 < (Dm θ (hc θ) - (-cos θ - 1 / 2) * S₁ θ (hc θ)) / sin θ := hC'
      have : 0 < Dm θ (hc θ) - (-cos θ - 1 / 2) * S₁ θ (hc θ) := by
        rwa [div_pos_iff_of_pos_right hs] at this
      intro h; linarith
    have h6 : 2 * cos θ + 1 ≠ 0 := by intro h; apply hd; linarith
    have h7 : 2 * cos θ - 1 ≠ 0 := by intro h; apply hc5; linarith
    have h4' : cos θ ^ 2 * 4 - 1 ≠ 0 := by intro h; apply h4; linarith
    have h5' : 2 * Dm θ (hc θ) - S₁ θ (hc θ) * (-(cos θ * 2) - 1) ≠ 0 := by
      intro h; apply h5; linarith
    have h6' : -(cos θ * 2) - 1 ≠ 0 := by intro h; apply h6; linarith
    have h7' : cos θ * 2 - 1 ≠ 0 := by intro h; apply h7; linarith
    field_simp
    linear_combination (0 : ℝ) * hcs
  rw [coreIntegrand_eq, key]

end Match

/-- An antiderivative of the middle-phase integrand at the matching root (for `κ₃² ≠ 0`). -/
def Rc (θ t : ℝ) : ℝ :=
  (1 + 1 / (2 * dd θ)) * (t + sin t) / 2 +
    (-sin θ / (2 * dd θ * Dm θ (hc θ))) / 2 * (S₁ θ (t - θ / 2) +
      (kappa3Sq θ * S₁ θ (t - θ / 2) * cos t + C₀ θ (t - θ / 2) * sin t) / (1 + kappa3Sq θ)) +
    (1 / (2 * Dm θ (hc θ))) / 2 * (C₀ θ (t - θ / 2) / kappa3Sq θ +
      (S₁ θ (t - θ / 2) * sin t + C₀ θ (t - θ / 2) * cos t) / (1 + kappa3Sq θ))

lemma one_add_kappa3Sq_pos {θ : ℝ} (hs : sin θ ≠ 0) : 0 < 1 + kappa3Sq θ := by
  have := neg_one_lt_kappa3Sq θ hs; linarith

lemma hasDerivAt_Rc {θ : ℝ} (hs : sin θ ≠ 0) (hK : kappa3Sq θ ≠ 0) (t : ℝ) :
    HasDerivAt (Rc θ) ((1 + Fc θ (t - θ / 2)) / 2 * (1 + cos t)) t := by
  have h1K := (one_add_kappa3Sq_pos hs).ne'
  have hu : HasDerivAt (fun x : ℝ => x - θ / 2) 1 t := (hasDerivAt_id' t).sub_const _
  have hC : HasDerivAt (fun x => C₀ θ (x - θ / 2)) (kappa3Sq θ * S₁ θ (t - θ / 2) * 1) t := by
    have := (hasDerivAt_C₀ θ (t - θ / 2)).comp t hu
    exact this
  have hS : HasDerivAt (fun x => S₁ θ (x - θ / 2)) (C₀ θ (t - θ / 2) * 1) t := by
    have := (hasDerivAt_S₁ θ (t - θ / 2)).comp t hu
    exact this
  have H1 := (((hasDerivAt_id' t).add (hasDerivAt_sin t)).const_mul (1 + 1 / (2 * dd θ))).div_const 2
  have H2 := (hS.add ((((hS.const_mul (kappa3Sq θ)).mul (hasDerivAt_cos t)).add
    (hC.mul (hasDerivAt_sin t))).div_const (1 + kappa3Sq θ))).const_mul
    ((-sin θ / (2 * dd θ * Dm θ (hc θ))) / 2)
  have H3 := ((hC.div_const (kappa3Sq θ)).add (((hS.mul (hasDerivAt_sin t)).add
    (hC.mul (hasDerivAt_cos t))).div_const (1 + kappa3Sq θ))).const_mul
    ((1 / (2 * Dm θ (hc θ))) / 2)
  have H := (H1.add H2).add H3
  unfold Rc
  refine H.congr_deriv ?_
  unfold Fc
  field_simp
  ring

/-- The closed form (15.22) of the three-phase area in terms of the switching angle:
`G₃ = sλ/3 + θ/4 + h/2 + (h - sG₁)/(2d)` with `h = θ/2 - t₁`. -/
def Psi2 (θ t : ℝ) : ℝ :=
  sin θ * lam3 θ t / 3 + θ / 4 + (θ / 2 - t) / 2 + ((θ / 2 - t) - sin θ * G1 θ t) / (2 * dd θ)

lemma continuous_Fc (θ : ℝ) : Continuous (Fc θ) := by
  unfold Fc
  have := continuous_C₀ θ
  have := continuous_S₁ θ
  fun_prop

lemma G3_eq_Psi2 {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : kappa3Sq θ ≠ 0) :
    G3 θ = Psi2 θ (threePhaseAngle θ) := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hd := dd_ne hθ1 hθ2 hK
  have hσ := sin_t₁_pos hθ1 hθ2
  have h1K := (one_add_kappa3Sq_pos hs.ne').ne'
  have hcs := sin_sq_add_cos_sq θ
  have hxy := sin_sq_add_cos_sq (threePhaseAngle θ)
  rw [G3_eq hθ1 hθ2]
  simp_rw [coreIntegrand_Fc hθ1 hθ2 hK]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_Rc hs.ne' hK x)
    (by
      apply Continuous.intervalIntegrable
      have := continuous_Fc θ
      fun_prop)]
  unfold Rc
  have e1 : θ - threePhaseAngle θ - θ / 2 = hc θ := by unfold hc; ring
  have e2 : threePhaseAngle θ - θ / 2 = -hc θ := by unfold hc; ring
  rw [e1, e2, C₀_neg', S₁_neg']
  have eC : C₀ θ (hc θ) = (1 - dd θ * G1 θ (threePhaseAngle θ)) * Dm θ (hc θ) / sin θ := by
    rw [eq_div_iff hs.ne', mul_comm, C₀_hc hθ1 hθ2]
  have eK : kappa3Sq θ = (cos θ ^ 2 - 1 / 4) / sin θ ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact kappa3Sq_mul θ hs.ne'
  rw [eC, S₁_hc hθ1 hθ2, sin_sub, cos_sub]
  have hKne := hK
  rw [eK] at hKne h1K ⊢
  unfold Psi2 lam3 G1 bb
  unfold dd at hd ⊢
  set x := cos (threePhaseAngle θ)
  set y := sin (threePhaseAngle θ)
  set t₁ := threePhaseAngle θ
  set D := Dm θ (hc θ)
  have h4 : 4 * cos θ ^ 2 - 1 ≠ 0 := by
    intro h; apply hKne; rw [show cos θ ^ 2 - 1 / 4 = (4 * cos θ ^ 2 - 1) / 4 by ring, h]; simp
  have h4' : cos θ ^ 2 * 4 - 1 ≠ 0 := by intro h; apply h4; linarith
  have h6 : 2 * cos θ + 1 ≠ 0 := by intro h; apply hd; linarith
  have h6' : -(cos θ * 2) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h8 : -(2 * cos θ) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h9 : sin θ ^ 2 * 4 + (cos θ ^ 2 * 4 - 1) ≠ 0 := by
    rw [show sin θ ^ 2 * 4 + (cos θ ^ 2 * 4 - 1) = 3 by linear_combination 4 * hcs]; norm_num
  field_simp
  linear_combination
    (-64) * (-48 * cos θ ^ 4 * x ^ 2 - 48 * cos θ ^ 4 * y ^ 2 + 32 * cos θ ^ 4 - 8 * cos θ ^ 3 * x -
      4 * cos θ ^ 2 * x + 8 * cos θ ^ 2 + 2 * cos θ * x + 24 * sin θ ^ 2 * x ^ 2 +
      24 * sin θ ^ 2 * y ^ 2 - 24 * sin θ ^ 2 - 15 * x ^ 2 + x - 15 * y ^ 2 + 14) * hcs +
    96 * (4 * sin θ ^ 2 - 3) ^ 2 * hxy


lemma Pd_t₁ {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    Pd θ (threePhaseAngle θ) = Dm θ (hc θ) * (2 * cos θ * cos (threePhaseAngle θ) -
      cos (threePhaseAngle θ) + 1) * (2 * cos θ + 3 * cos (threePhaseAngle θ) + 1) /
      (8 * sin θ ^ 2 * sin (threePhaseAngle θ)) := by
  have hs := sin_pos' hθ1 hθ2
  have hσ := sin_t₁_pos hθ1 hθ2
  have hcs := sin_sq_add_cos_sq θ
  have hxy := sin_sq_add_cos_sq (threePhaseAngle θ)
  have eC : C₀ θ (hc θ) = (1 - dd θ * G1 θ (threePhaseAngle θ)) * Dm θ (hc θ) / sin θ := by
    rw [eq_div_iff hs.ne', mul_comm, C₀_hc hθ1 hθ2]
  have eK : kappa3Sq θ = (cos θ ^ 2 - 1 / 4) / sin θ ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact kappa3Sq_mul θ hs.ne'
  unfold Pd
  rw [show θ / 2 - threePhaseAngle θ = hc θ from rfl, eC, S₁_hc hθ1 hθ2, eK]
  set D := Dm θ (hc θ)
  unfold G1 bb dd
  set x := cos (threePhaseAngle θ)
  set y := sin (threePhaseAngle θ)
  field_simp
  linear_combination 256 * D * x * (2 * cos θ * x - x + 1) * hcs


/-- The numerator of `t₁'(θ)` (an elementary polynomial in `c, s, cos t₁, sin t₁, h`). -/
def tpN (c s x y h : ℝ) : ℝ :=
  32 * c^5 * y - 48 * c^4 * h + 48 * c^4 * x * y + 16 * c^4 * y - 48 * c^3 * h * x + 24 * c^3 * h + 24 * c^3 * s - 24 * c^3 * x * y - 40 * c^3 * y - 36 * c^2 * h * x^2 + 36 * c^2 * h + 24 * c^2 * s * x - 12 * c^2 * s - 48 * c^2 * x * y - 32 * c^2 * y + 18 * c * h * x^2 + 12 * c * h * x - 30 * c * h + 18 * c * s * x^2 - 18 * c * s + 24 * c * x * y + 8 * c * y - 9 * s * x^2 - 6 * s * x + 15 * s + 16 * y

lemma PmTheta_t₁ {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : kappa3Sq θ ≠ 0) :
    PmTheta θ (threePhaseAngle θ) = -(Dm θ (hc θ) * tpN (cos θ) (sin θ) (cos (threePhaseAngle θ))
      (sin (threePhaseAngle θ)) (hc θ)) /
      (16 * sin θ ^ 3 * sin (threePhaseAngle θ) * (2 * cos θ - 1) * (2 * cos θ + 1)) := by
  have hs := sin_pos' hθ1 hθ2
  have hσ := sin_t₁_pos hθ1 hθ2
  have hcs := sin_sq_add_cos_sq θ
  have hxy := sin_sq_add_cos_sq (threePhaseAngle θ)
  have hd := dd_ne hθ1 hθ2 hK
  have hc5 : cos θ - 1 / 2 ≠ 0 := by have := cos_neg' hθ1 hθ2; intro h; linarith
  have eC : C₀ θ (hc θ) = (1 - dd θ * G1 θ (threePhaseAngle θ)) * Dm θ (hc θ) / sin θ := by
    rw [eq_div_iff hs.ne', mul_comm, C₀_hc hθ1 hθ2]
  have eK : kappa3Sq θ = (cos θ ^ 2 - 1 / 4) / sin θ ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact kappa3Sq_mul θ hs.ne'
  have hKne := hK
  rw [eK] at hKne
  unfold PmTheta
  dsimp only
  rw [show θ / 2 - threePhaseAngle θ = hc θ from rfl, eC, S₁_hc hθ1 hθ2, eK]
  set D := Dm θ (hc θ)
  unfold G1 bb dd dK tpN
  unfold dd at hd
  set x := cos (threePhaseAngle θ)
  set y := sin (threePhaseAngle θ)
  have h4 : 4 * cos θ ^ 2 - 1 ≠ 0 := by
    intro h; apply hKne; rw [show cos θ ^ 2 - 1 / 4 = (4 * cos θ ^ 2 - 1) / 4 by ring, h]; simp
  have h4' : cos θ ^ 2 * 4 - 1 ≠ 0 := by intro h; apply h4; linarith
  have h6 : 2 * cos θ + 1 ≠ 0 := by intro h; apply hd; linarith
  have h6' : -(cos θ * 2) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h8 : -(2 * cos θ) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h7 : 2 * cos θ - 1 ≠ 0 := by intro h; apply hc5; linarith
  have h7' : cos θ * 2 - 1 ≠ 0 := by intro h; apply h7; linarith
  have h9 : 1 + cos θ * 2 ≠ 0 := by intro h; apply h6; linarith
  have h10 : cos θ * 2 + 1 ≠ 0 := by intro h; apply h6; linarith
  set h := hc θ
  field_simp
  linear_combination (2048*D*(32*cos θ^6*sin θ*x^2 + 64*cos θ^5*sin θ^2*x*y - 32*cos θ^5*sin θ*x^2 + 32*cos θ^5*sin θ*x + 16*cos θ^5*y + 24*cos θ^4*h*x^2 - 24*cos θ^4*h + 32*cos θ^4*sin θ^3*y^2 + 32*cos θ^4*sin θ^2*y - 8*cos θ^4*sin θ*x^2 - 16*cos θ^4*sin θ*x + 8*cos θ^4*sin θ + 24*cos θ^4*x*y + 8*cos θ^4*y - 12*cos θ^3*h*x^2 + 12*cos θ^3*h - 32*cos θ^3*sin θ^2*x*y + 4*cos θ^3*sin θ*x^2 - 16*cos θ^3*sin θ*x + 12*cos θ^3*sin θ - 12*cos θ^3*x*y - 8*cos θ^3*y - 24*cos θ^2*h*sin θ^2*x^2 - 24*cos θ^2*h*sin θ^2*y^2 + 24*cos θ^2*h*sin θ^2 - 6*cos θ^2*h*x^2 + 6*cos θ^2*h - 16*cos θ^2*sin θ^3*y^2 - 16*cos θ^2*sin θ^2*y + 4*cos θ^2*sin θ*x^2 + 8*cos θ^2*sin θ*x - 10*cos θ^2*sin θ - 6*cos θ^2*x*y - 10*cos θ^2*y + 12*cos θ*h*sin θ^2*x^2 + 12*cos θ*h*sin θ^2*y^2 - 12*cos θ*h*sin θ^2 + 3*cos θ*h*x^2 - 3*cos θ*h + 12*cos θ*sin θ^3*x^2 + 12*cos θ*sin θ^3*y^2 - 12*cos θ*sin θ^3 + 4*cos θ*sin θ^2*x*y + cos θ*sin θ*x^2 + 2*cos θ*sin θ*x - 3*cos θ*sin θ + 3*cos θ*x*y + cos θ*y + 24*h*sin θ^4*x^2 + 24*h*sin θ^4*y^2 - 24*h*sin θ^4 - 18*h*sin θ^2*x^2 - 18*h*sin θ^2*y^2 + 18*h*sin θ^2 - 6*sin θ^3*x^2 - 4*sin θ^3*y^2 + 6*sin θ^3 + 2*sin θ^2*y - sin θ*x^2 - sin θ*x + 2*sin θ + 2*y)) * hcs +
    (-3072*D*sin θ^2*(4*sin θ^2 - 3)*(2*cos θ*h + 2*cos θ*sin θ + 4*h*sin θ^2 - 4*h - sin θ)) * hxy

lemma t₁_facs {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) :
    2 * cos θ * cos (threePhaseAngle θ) - cos (threePhaseAngle θ) + 1 ≠ 0 ∧
      2 * cos θ + 3 * cos (threePhaseAngle θ) + 1 ≠ 0 := by
  have hspec := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hP := (Pd_neg_of_zero hθ1 hθ2 hspec.1 hspec.2).ne
  rw [Pd_t₁ hθ1 hθ2] at hP
  constructor <;> intro h <;> apply hP <;> simp [h]

/-- The derivative of the matching root, in elementary form. -/
lemma hasDerivAt_t₁ {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : kappa3Sq θ ≠ 0) :
    HasDerivAt threePhaseAngle
      (tpN (cos θ) (sin θ) (cos (threePhaseAngle θ)) (sin (threePhaseAngle θ)) (hc θ) /
        (2 * sin θ * (2 * cos θ - 1) * (2 * cos θ + 1) *
          (2 * cos θ * cos (threePhaseAngle θ) - cos (threePhaseAngle θ) + 1) *
          (2 * cos θ + 3 * cos (threePhaseAngle θ) + 1))) θ := by
  have H := hasDerivAt_threePhaseAngle hθ1 hθ2 hK
  convert H using 1
  have hs := sin_pos' hθ1 hθ2
  have hσ := sin_t₁_pos hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hd := dd_ne hθ1 hθ2 hK
  have hc5 : cos θ - 1 / 2 ≠ 0 := by have := cos_neg' hθ1 hθ2; intro h; linarith
  have h6 : 2 * cos θ + 1 ≠ 0 := by intro h; apply hd; unfold dd; linarith
  have h7 : 2 * cos θ - 1 ≠ 0 := by intro h; apply hc5; linarith
  obtain ⟨f1, f2⟩ := t₁_facs hθ1 hθ2
  rw [PmTheta_t₁ hθ1 hθ2 hK, Pd_t₁ hθ1 hθ2]
  field_simp
  ring

/-- The closed form of `∫_{-h}^{h} F(ξ) F(-ξ) dξ` in terms of `s`, `d`, `κ₃²`, `G₁` and `h`. -/
def FGe (s d K g h : ℝ) : ℝ :=
  ((2 * h - 4 * s * g + (1 - 2 * d * g - d * g ^ 2) * h + s * g * (1 - d * g)) / d ^ 2 -
    (g * (1 - d * g) / s - (1 - 2 * d * g - d * g ^ 2) * h / s ^ 2) / K) / 4

def FG (θ t : ℝ) : ℝ := FGe (sin θ) (dd θ) (kappa3Sq θ) (G1 θ t) (θ / 2 - t)

/-- The partial derivatives of `Psi2` (along the matching curve). -/
def PsiA (θ t : ℝ) : ℝ :=
  sin θ / (3 * sin t) + 1 / 2 + ((1 / 2 - (sin θ * cos t - cos θ * sin t) / sin t) * (2 * dd θ) -
    2 * sin θ * ((θ / 2 - t) - sin θ * G1 θ t)) / (4 * dd θ ^ 2)

def PsiB (θ t : ℝ) : ℝ :=
  (1 - cos t + 2 * cos θ * cos t) / (6 * sin t ^ 2) - 1 / 2 +
    (-1 - (cos t / 2 - bb θ) / sin t ^ 2) / (2 * dd θ)

lemma hasDerivAt_Psi2_curve {θ T : ℝ} {u : ℝ → ℝ} (hs : 0 < sin θ) (hσ : 0 < sin (u θ))
    (hd : dd θ ≠ 0) (ht : HasDerivAt u T θ) :
    HasDerivAt (fun x => Psi2 x (u x)) (PsiA θ (u θ) + PsiB θ (u θ) * T) θ := by
  have hcs := sin_sq_add_cos_sq θ
  have hxy := sin_sq_add_cos_sq (u θ)
  have hcx := ht.cos
  have hsx := ht.sin
  have hS := hasDerivAt_sin θ
  have hC := hasDerivAt_cos θ
  have hden : 2 * sin θ * sin (u θ) ≠ 0 := by positivity
  have hd2 : sin θ * sin (u θ) ≠ 0 := by positivity
  have hdd : 2 * (-cos θ - 1 / 2) ≠ 0 := by unfold dd at hd; intro h; apply hd; linarith
  have num := ((hasDerivAt_const θ (1 : ℝ)).sub (hC.const_mul 2)).sub hcx
  have den := (hS.const_mul 2).mul hsx
  have P1 := (hS.mul (num.div den hden)).div_const 3
  have P2 := (hasDerivAt_id' θ).div_const 4
  have P3 := (((hasDerivAt_id' θ).div_const 2).sub ht).div_const 2
  have n2 := ((((hasDerivAt_const θ (1 / 2 : ℝ)).sub hC).mul hcx).sub_const (1 / 2)).sub (hS.mul hsx)
  have d2 := hS.mul hsx
  have P4 := ((((hasDerivAt_id' θ).div_const 2).sub ht).sub (hS.mul (n2.div d2 hd2))).div
    ((hC.neg.sub_const (1 / 2)).const_mul 2) hdd
  have H := ((P1.add P2).add P3).add P4
  unfold Psi2 lam3 G1 bb dd
  refine H.congr_deriv ?_
  unfold PsiA PsiB G1 dd bb
  unfold dd at hd
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply]
  set x := cos (u θ)
  set y := sin (u θ)
  have h6' : -(cos θ * 2) - 1 ≠ 0 := by intro h; apply hd; linarith
  have h8 : -(2 * cos θ) - 1 ≠ 0 := by intro h; apply hd; linarith
  have h9 : 1 + cos θ * 2 ≠ 0 := by intro h; apply hd; linarith
  have h10 : cos θ * 2 + 1 ≠ 0 := by intro h; apply hd; linarith
  field_simp
  linear_combination (768*T*sin θ*(x^2 + y^2 - 1)) * hcs +
    (-96*T*sin θ*(-2*cos θ + 8*sin θ^2 - 7)) * hxy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The derivative identity behind Lemma 15.3.1: along the matching curve,
`d/dθ Psi2(θ, t₁(θ)) = -s ∫_{-h}^{h} F(ξ) F(-ξ) dξ`, in elementary form. -/
lemma PsiA_add_PsiB {θ t : ℝ} (hs : 0 < sin θ) (hσ : 0 < sin t) (hd : dd θ ≠ 0)
    (hc5 : 2 * cos θ - 1 ≠ 0)
    (f1 : 2 * cos θ * cos t - cos t + 1 ≠ 0) (f2 : 2 * cos θ + 3 * cos t + 1 ≠ 0) :
    PsiA θ t + PsiB θ t * (tpN (cos θ) (sin θ) (cos t) (sin t) (θ / 2 - t) /
        (2 * sin θ * (2 * cos θ - 1) * (2 * cos θ + 1) * (2 * cos θ * cos t - cos t + 1) *
          (2 * cos θ + 3 * cos t + 1))) = -sin θ * FG θ t := by
  have hcs := sin_sq_add_cos_sq θ
  have hxy := sin_sq_add_cos_sq t
  unfold PsiA PsiB FG FGe G1 kappa3Sq dd bb tpN
  unfold dd at hd
  set x := cos t
  set y := sin t
  have h6 : 2 * cos θ + 1 ≠ 0 := by intro h; apply hd; linarith
  have h4 : 4 * cos θ ^ 2 - 1 ≠ 0 := by
    rw [show 4 * cos θ ^ 2 - 1 = (2 * cos θ - 1) * (2 * cos θ + 1) by ring]; exact mul_ne_zero hc5 h6
  have h4' : cos θ ^ 2 * 4 - 1 ≠ 0 := by intro h; apply h4; linarith
  have h6' : -(cos θ * 2) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h8 : -(2 * cos θ) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h7' : cos θ * 2 - 1 ≠ 0 := by intro h; apply hc5; linarith
  have h9 : 1 + cos θ * 2 ≠ 0 := by intro h; apply h6; linarith
  have h10 : cos θ * 2 + 1 ≠ 0 := by intro h; apply h6; linarith
  have f1' : x * (2 * cos θ - 1) + 1 ≠ 0 := by intro h; apply f1; linarith
  field_simp
  linear_combination (192*(512*cos θ^8*x*y - 768*cos θ^7*t*x^3 + 768*cos θ^7*t*x + 384*cos θ^7*x^3*θ + 768*cos θ^7*x^2*y + 512*cos θ^7*x*y - 384*cos θ^7*x*θ - 768*cos θ^7*y^3 + 1024*cos θ^7*y - 384*cos θ^6*sin θ*x^3 + 384*cos θ^6*sin θ*x - 1152*cos θ^6*t*x^4 - 384*cos θ^6*t*x^2 - 1152*cos θ^6*t*y^2 + 1536*cos θ^6*t + 576*cos θ^6*x^4*θ + 192*cos θ^6*x^2*θ - 1152*cos θ^6*x*y^3 + 1664*cos θ^6*x*y - 384*cos θ^6*y^3 + 576*cos θ^6*y^2*θ + 768*cos θ^6*y - 768*cos θ^6*θ + 768*cos θ^5*sin θ^2*t*x^3 + 768*cos θ^5*sin θ^2*t*x*y^2 - 768*cos θ^5*sin θ^2*t*x - 384*cos θ^5*sin θ^2*x^3*θ + 768*cos θ^5*sin θ^2*x^2*y - 384*cos θ^5*sin θ^2*x*y^2*θ + 384*cos θ^5*sin θ^2*x*θ + 768*cos θ^5*sin θ^2*y^3 - 768*cos θ^5*sin θ^2*y - 576*cos θ^5*sin θ*x^4 - 192*cos θ^5*sin θ*x^2 - 576*cos θ^5*sin θ*y^2 + 768*cos θ^5*sin θ + 576*cos θ^5*t*x^4 - 1152*cos θ^5*t*x^3 - 192*cos θ^5*t*x^2 - 1152*cos θ^5*t*x*y^2 + 1152*cos θ^5*t*x + 576*cos θ^5*t*y^2 - 384*cos θ^5*t - 288*cos θ^5*x^4*θ + 576*cos θ^5*x^3*θ + 96*cos θ^5*x^2*θ + 576*cos θ^5*x*y^3 + 576*cos θ^5*x*y^2*θ - 576*cos θ^5*x*y - 576*cos θ^5*x*θ + 576*cos θ^5*y^3 - 288*cos θ^5*y^2*θ - 512*cos θ^5*y + 192*cos θ^5*θ + 384*cos θ^4*sin θ^3*x^3 + 384*cos θ^4*sin θ^3*x*y^2 - 384*cos θ^4*sin θ^3*x + 1152*cos θ^4*sin θ^2*t*x^4 + 1152*cos θ^4*sin θ^2*t*x^2*y^2 + 384*cos θ^4*sin θ^2*t*x^2 + 1536*cos θ^4*sin θ^2*t*y^2 - 1536*cos θ^4*sin θ^2*t - 576*cos θ^4*sin θ^2*x^4*θ + 1152*cos θ^4*sin θ^2*x^3*y - 576*cos θ^4*sin θ^2*x^2*y^2*θ + 384*cos θ^4*sin θ^2*x^2*y - 192*cos θ^4*sin θ^2*x^2*θ + 1152*cos θ^4*sin θ^2*x*y^3 - 1152*cos θ^4*sin θ^2*x*y + 384*cos θ^4*sin θ^2*y^3 - 768*cos θ^4*sin θ^2*y^2*θ - 384*cos θ^4*sin θ^2*y + 768*cos θ^4*sin θ^2*θ + 288*cos θ^4*sin θ*x^4 - 576*cos θ^4*sin θ*x^3 - 96*cos θ^4*sin θ*x^2 - 576*cos θ^4*sin θ*x*y^2 + 576*cos θ^4*sin θ*x + 288*cos θ^4*sin θ*y^2 - 192*cos θ^4*sin θ - 288*cos θ^4*t*x^4 - 864*cos θ^4*t*x^2*y^2 + 768*cos θ^4*t*x^2 + 288*cos θ^4*t*y^2 - 480*cos θ^4*t + 144*cos θ^4*x^4*θ + 432*cos θ^4*x^2*y^2*θ - 384*cos θ^4*x^2*θ + 576*cos θ^4*x*y^3 - 960*cos θ^4*x*y + 576*cos θ^4*y^3 - 144*cos θ^4*y^2*θ - 832*cos θ^4*y + 240*cos θ^4*θ - 768*cos θ^3*sin θ^4*t*x^3 - 768*cos θ^3*sin θ^4*t*x*y^2 + 768*cos θ^3*sin θ^4*t*x + 384*cos θ^3*sin θ^4*x^3*θ - 768*cos θ^3*sin θ^4*x^2*y + 384*cos θ^3*sin θ^4*x*y^2*θ - 384*cos θ^3*sin θ^4*x*θ - 768*cos θ^3*sin θ^4*y^3 + 768*cos θ^3*sin θ^4*y + 576*cos θ^3*sin θ^3*x^4 + 576*cos θ^3*sin θ^3*x^2*y^2 + 192*cos θ^3*sin θ^3*x^2 + 768*cos θ^3*sin θ^3*y^2 - 768*cos θ^3*sin θ^3 - 576*cos θ^3*sin θ^2*t*x^4 + 1920*cos θ^3*sin θ^2*t*x^3 - 576*cos θ^3*sin θ^2*t*x^2*y^2 + 192*cos θ^3*sin θ^2*t*x^2 + 1920*cos θ^3*sin θ^2*t*x*y^2 - 1920*cos θ^3*sin θ^2*t*x - 384*cos θ^3*sin θ^2*t*y^2 + 384*cos θ^3*sin θ^2*t + 288*cos θ^3*sin θ^2*x^4*θ - 576*cos θ^3*sin θ^2*x^3*y - 960*cos θ^3*sin θ^2*x^3*θ + 288*cos θ^3*sin θ^2*x^2*y^2*θ + 192*cos θ^3*sin θ^2*x^2*y - 96*cos θ^3*sin θ^2*x^2*θ - 576*cos θ^3*sin θ^2*x*y^3 - 960*cos θ^3*sin θ^2*x*y^2*θ + 576*cos θ^3*sin θ^2*x*y + 960*cos θ^3*sin θ^2*x*θ + 192*cos θ^3*sin θ^2*y^3 + 192*cos θ^3*sin θ^2*y^2*θ - 192*cos θ^3*sin θ^2*y - 192*cos θ^3*sin θ^2*θ - 144*cos θ^3*sin θ*x^4 - 432*cos θ^3*sin θ*x^2*y^2 + 384*cos θ^3*sin θ*x^2 + 144*cos θ^3*sin θ*y^2 - 240*cos θ^3*sin θ + 144*cos θ^3*t*x^4 - 144*cos θ^3*t*x^3 + 432*cos θ^3*t*x^2*y^2 - 480*cos θ^3*t*x^2 - 288*cos θ^3*t*x*y^2 + 144*cos θ^3*t*x - 432*cos θ^3*t*y^2 + 336*cos θ^3*t - 72*cos θ^3*x^4*θ + 72*cos θ^3*x^3*θ - 216*cos θ^3*x^2*y^2*θ - 144*cos θ^3*x^2*y + 240*cos θ^3*x^2*θ - 288*cos θ^3*x*y^3 + 144*cos θ^3*x*y^2*θ + 48*cos θ^3*x*y - 72*cos θ^3*x*θ - 144*cos θ^3*y^3 + 216*cos θ^3*y^2*θ - 32*cos θ^3*y - 168*cos θ^3*θ - 384*cos θ^2*sin θ^5*x^3 - 384*cos θ^2*sin θ^5*x*y^2 + 384*cos θ^2*sin θ^5*x - 1152*cos θ^2*sin θ^4*t*x^4 - 1152*cos θ^2*sin θ^4*t*x^2*y^2 - 384*cos θ^2*sin θ^4*t*x^2 - 1536*cos θ^2*sin θ^4*t*y^2 + 1536*cos θ^2*sin θ^4*t + 576*cos θ^2*sin θ^4*x^4*θ - 1152*cos θ^2*sin θ^4*x^3*y + 576*cos θ^2*sin θ^4*x^2*y^2*θ - 384*cos θ^2*sin θ^4*x^2*y + 192*cos θ^2*sin θ^4*x^2*θ - 1152*cos θ^2*sin θ^4*x*y^3 + 1152*cos θ^2*sin θ^4*x*y - 384*cos θ^2*sin θ^4*y^3 + 768*cos θ^2*sin θ^4*y^2*θ + 384*cos θ^2*sin θ^4*y - 768*cos θ^2*sin θ^4*θ - 288*cos θ^2*sin θ^3*x^4 + 960*cos θ^2*sin θ^3*x^3 - 288*cos θ^2*sin θ^3*x^2*y^2 + 96*cos θ^2*sin θ^3*x^2 + 960*cos θ^2*sin θ^3*x*y^2 - 960*cos θ^2*sin θ^3*x - 192*cos θ^2*sin θ^3*y^2 + 192*cos θ^2*sin θ^3 + 1440*cos θ^2*sin θ^2*t*x^4 + 1440*cos θ^2*sin θ^2*t*x^2*y^2 - 384*cos θ^2*sin θ^2*t*x^2 + 1056*cos θ^2*sin θ^2*t*y^2 - 1056*cos θ^2*sin θ^2*t - 720*cos θ^2*sin θ^2*x^4*θ + 576*cos θ^2*sin θ^2*x^3*y - 720*cos θ^2*sin θ^2*x^2*y^2*θ - 192*cos θ^2*sin θ^2*x^2*y + 192*cos θ^2*sin θ^2*x^2*θ + 576*cos θ^2*sin θ^2*x*y^3 - 576*cos θ^2*sin θ^2*x*y - 192*cos θ^2*sin θ^2*y^3 - 528*cos θ^2*sin θ^2*y^2*θ + 192*cos θ^2*sin θ^2*y + 528*cos θ^2*sin θ^2*θ + 72*cos θ^2*sin θ*x^4 - 72*cos θ^2*sin θ*x^3 + 216*cos θ^2*sin θ*x^2*y^2 - 240*cos θ^2*sin θ*x^2 - 144*cos θ^2*sin θ*x*y^2 + 72*cos θ^2*sin θ*x - 216*cos θ^2*sin θ*y^2 + 168*cos θ^2*sin θ - 504*cos θ^2*t*x^4 - 432*cos θ^2*t*x^2*y^2 + 264*cos θ^2*t*x^2 - 216*cos θ^2*t*y^2 + 240*cos θ^2*t + 252*cos θ^2*x^4*θ + 216*cos θ^2*x^2*y^2*θ - 132*cos θ^2*x^2*θ - 72*cos θ^2*x*y^3 + 64*cos θ^2*x*y - 216*cos θ^2*y^3 + 108*cos θ^2*y^2*θ + 224*cos θ^2*y - 120*cos θ^2*θ + 768*cos θ*sin θ^6*t*x^3 + 768*cos θ*sin θ^6*t*x*y^2 - 768*cos θ*sin θ^6*t*x - 384*cos θ*sin θ^6*x^3*θ + 768*cos θ*sin θ^6*x^2*y - 384*cos θ*sin θ^6*x*y^2*θ + 384*cos θ*sin θ^6*x*θ + 768*cos θ*sin θ^6*y^3 - 768*cos θ*sin θ^6*y - 576*cos θ*sin θ^5*x^4 - 576*cos θ*sin θ^5*x^2*y^2 - 192*cos θ*sin θ^5*x^2 - 768*cos θ*sin θ^5*y^2 + 768*cos θ*sin θ^5 + 576*cos θ*sin θ^4*t*x^4 - 2688*cos θ*sin θ^4*t*x^3 + 576*cos θ*sin θ^4*t*x^2*y^2 - 192*cos θ*sin θ^4*t*x^2 - 2688*cos θ*sin θ^4*t*x*y^2 + 2688*cos θ*sin θ^4*t*x + 384*cos θ*sin θ^4*t*y^2 - 384*cos θ*sin θ^4*t - 288*cos θ*sin θ^4*x^4*θ + 576*cos θ*sin θ^4*x^3*y + 1344*cos θ*sin θ^4*x^3*θ - 288*cos θ*sin θ^4*x^2*y^2*θ - 960*cos θ*sin θ^4*x^2*y + 96*cos θ*sin θ^4*x^2*θ + 576*cos θ*sin θ^4*x*y^3 + 1344*cos θ*sin θ^4*x*y^2*θ - 576*cos θ*sin θ^4*x*y - 1344*cos θ*sin θ^4*x*θ - 960*cos θ*sin θ^4*y^3 - 192*cos θ*sin θ^4*y^2*θ + 960*cos θ*sin θ^4*y + 192*cos θ*sin θ^4*θ + 720*cos θ*sin θ^3*x^4 + 720*cos θ*sin θ^3*x^2*y^2 - 192*cos θ*sin θ^3*x^2 + 528*cos θ*sin θ^3*y^2 - 528*cos θ*sin θ^3 - 720*cos θ*sin θ^2*t*x^4 + 2064*cos θ*sin θ^2*t*x^3 - 720*cos θ*sin θ^2*t*x^2*y^2 + 672*cos θ*sin θ^2*t*x^2 + 2064*cos θ*sin θ^2*t*x*y^2 - 2064*cos θ*sin θ^2*t*x - 48*cos θ*sin θ^2*t*y^2 + 48*cos θ*sin θ^2*t + 360*cos θ*sin θ^2*x^4*θ - 288*cos θ*sin θ^2*x^3*y - 1032*cos θ*sin θ^2*x^3*θ + 360*cos θ*sin θ^2*x^2*y^2*θ + 336*cos θ*sin θ^2*x^2*y - 336*cos θ*sin θ^2*x^2*θ - 288*cos θ*sin θ^2*x*y^3 - 1032*cos θ*sin θ^2*x*y^2*θ + 288*cos θ*sin θ^2*x*y + 1032*cos θ*sin θ^2*x*θ + 336*cos θ*sin θ^2*y^3 + 24*cos θ*sin θ^2*y^2*θ - 336*cos θ*sin θ^2*y - 24*cos θ*sin θ^2*θ - 252*cos θ*sin θ*x^4 - 216*cos θ*sin θ*x^2*y^2 + 132*cos θ*sin θ*x^2 - 108*cos θ*sin θ*y^2 + 120*cos θ*sin θ + 252*cos θ*t*x^4 - 528*cos θ*t*x^3 + 216*cos θ*t*x^2*y^2 - 300*cos θ*t*x^2 - 504*cos θ*t*x*y^2 + 528*cos θ*t*x - 36*cos θ*t*y^2 + 48*cos θ*t - 126*cos θ*x^4*θ + 264*cos θ*x^3*θ - 108*cos θ*x^2*y^2*θ + 24*cos θ*x^2*y + 150*cos θ*x^2*θ + 36*cos θ*x*y^3 + 252*cos θ*x*y^2*θ + 16*cos θ*x*y - 264*cos θ*x*θ + 12*cos θ*y^3 + 18*cos θ*y^2*θ + 24*cos θ*y - 24*cos θ*θ + 384*sin θ^7*x^3 + 384*sin θ^7*x*y^2 - 384*sin θ^7*x + 1152*sin θ^6*t*x^4 + 1152*sin θ^6*t*x^2*y^2 + 384*sin θ^6*t*x^2 + 1536*sin θ^6*t*y^2 - 1536*sin θ^6*t - 576*sin θ^6*x^4*θ + 1152*sin θ^6*x^3*y - 576*sin θ^6*x^2*y^2*θ + 384*sin θ^6*x^2*y - 192*sin θ^6*x^2*θ + 1152*sin θ^6*x*y^3 - 1152*sin θ^6*x*y + 384*sin θ^6*y^3 - 768*sin θ^6*y^2*θ - 384*sin θ^6*y + 768*sin θ^6*θ + 288*sin θ^5*x^4 - 1344*sin θ^5*x^3 + 288*sin θ^5*x^2*y^2 - 96*sin θ^5*x^2 - 1344*sin θ^5*x*y^2 + 1344*sin θ^5*x + 192*sin θ^5*y^2 - 192*sin θ^5 - 2592*sin θ^4*t*x^4 - 2592*sin θ^4*t*x^2*y^2 - 2592*sin θ^4*t*y^2 + 2592*sin θ^4*t + 1296*sin θ^4*x^4*θ - 1728*sin θ^4*x^3*y + 1296*sin θ^4*x^2*y^2*θ - 192*sin θ^4*x^2*y - 1728*sin θ^4*x*y^3 + 1728*sin θ^4*x*y - 192*sin θ^4*y^3 + 1296*sin θ^4*y^2*θ + 192*sin θ^4*y - 1296*sin θ^4*θ - 360*sin θ^3*x^4 + 1032*sin θ^3*x^3 - 360*sin θ^3*x^2*y^2 + 336*sin θ^3*x^2 + 1032*sin θ^3*x*y^2 - 1032*sin θ^3*x - 24*sin θ^3*y^2 + 24*sin θ^3 + 1944*sin θ^2*t*x^4 + 1944*sin θ^2*t*x^2*y^2 - 648*sin θ^2*t*x^2 + 1296*sin θ^2*t*y^2 - 1296*sin θ^2*t - 972*sin θ^2*x^4*θ + 648*sin θ^2*x^3*y - 972*sin θ^2*x^2*y^2*θ + 24*sin θ^2*x^2*y + 324*sin θ^2*x^2*θ + 648*sin θ^2*x*y^3 - 648*sin θ^2*x*y + 24*sin θ^2*y^3 - 648*sin θ^2*y^2*θ - 24*sin θ^2*y + 648*sin θ^2*θ + 126*sin θ*x^4 - 264*sin θ*x^3 + 108*sin θ*x^2*y^2 - 150*sin θ*x^2 - 252*sin θ*x*y^2 + 264*sin θ*x - 18*sin θ*y^2 + 24*sin θ - 486*t*x^4 - 486*t*x^2*y^2 + 324*t*x^2 - 162*t*y^2 + 162*t + 243*x^4*θ + 243*x^2*y^2*θ - 162*x^2*θ + 16*x*y + 24*y^3 + 81*y^2*θ - 16*y - 81*θ)) * hcs +
    (-288*(4*sin θ^2 - 3)^2*(32*cos θ*sin θ^4*t*x - 16*cos θ*sin θ^4*x*θ + 32*cos θ*sin θ^4*y - 24*cos θ*sin θ^3*x^2 - 32*cos θ*sin θ^3 + 24*cos θ*sin θ^2*t*x^2 - 96*cos θ*sin θ^2*t*x + 16*cos θ*sin θ^2*t - 12*cos θ*sin θ^2*x^2*θ + 24*cos θ*sin θ^2*x*y + 48*cos θ*sin θ^2*x*θ - 24*cos θ*sin θ^2*y - 8*cos θ*sin θ^2*θ + 18*cos θ*sin θ*x^2 + 6*cos θ*sin θ - 18*cos θ*t*x^2 + 36*cos θ*t*x + 6*cos θ*t + 9*cos θ*x^2*θ - 18*cos θ*x*θ - 3*cos θ*θ + 16*sin θ^5*x + 48*sin θ^4*t*x^2 + 64*sin θ^4*t - 24*sin θ^4*x^2*θ + 48*sin θ^4*x*y + 16*sin θ^4*y - 32*sin θ^4*θ + 12*sin θ^3*x^2 - 48*sin θ^3*x + 8*sin θ^3 - 84*sin θ^2*t*x^2 - 76*sin θ^2*t + 42*sin θ^2*x^2*θ - 48*sin θ^2*x*y + 38*sin θ^2*θ - 9*sin θ*x^2 + 18*sin θ*x + 3*sin θ + 36*t*x^2 + 12*t - 18*x^2*θ - 6*θ)) * hxy

/-- The derivative of `G₃` (Lemma 15.3.1, in closed form) where `κ₃² ≠ 0`. -/
lemma hasDerivAt_G3 {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : kappa3Sq θ ≠ 0) :
    HasDerivAt G3 (-sin θ * FG θ (threePhaseAngle θ)) θ := by
  have hs := sin_pos' hθ1 hθ2
  have hσ := sin_t₁_pos hθ1 hθ2
  have hd := dd_ne hθ1 hθ2 hK
  have hc5 : 2 * cos θ - 1 ≠ 0 := by have := cos_neg' hθ1 hθ2; intro h; linarith
  obtain ⟨f1, f2⟩ := t₁_facs hθ1 hθ2
  have H := hasDerivAt_Psi2_curve hs hσ hd (hasDerivAt_t₁ hθ1 hθ2 hK)
  refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
  · exact PsiA_add_PsiB hs hσ hd hc5 f1 f2
  · have hmem : θ ∈ Ioo (π / 2) π := ⟨hθ1, hθ2⟩
    filter_upwards [isOpen_Ioo.mem_nhds hmem,
      (continuousAt_kappa3Sq hs.ne').eventually_ne hK] with x hx hKx
    exact G3_eq_Psi2 hx.1 hx.2 hKx

/-! ## The integral `∫ F(ξ) F(-ξ)` in closed form -/

/-- An antiderivative of `F(ξ) F(-ξ)`. -/
def Qc (θ ξ : ℝ) : ℝ :=
  (1 / (2 * dd θ)) ^ 2 * ξ +
    2 * (1 / (2 * dd θ)) * (-sin θ / (2 * dd θ * Dm θ (hc θ))) * S₁ θ ξ +
    (-sin θ / (2 * dd θ * Dm θ (hc θ))) ^ 2 * (ξ + S₁ θ ξ * C₀ θ ξ) / 2 -
    (1 / (2 * Dm θ (hc θ))) ^ 2 * (S₁ θ ξ * C₀ θ ξ - ξ) / (2 * kappa3Sq θ)

lemma hasDerivAt_Qc {θ : ℝ} (hK : kappa3Sq θ ≠ 0) (hd : dd θ ≠ 0) (hD : Dm θ (hc θ) ≠ 0)
    (ξ : ℝ) : HasDerivAt (Qc θ) (Fc θ ξ * Fc θ (-ξ)) ξ := by
  have hC := hasDerivAt_C₀ θ ξ
  have hS := hasDerivAt_S₁ θ ξ
  have hid := hasDerivAt_id' ξ
  have H := (((hid.const_mul ((1 / (2 * dd θ)) ^ 2)).add
    (hS.const_mul (2 * (1 / (2 * dd θ)) * (-sin θ / (2 * dd θ * Dm θ (hc θ)))))).add
    (((hid.add (hS.mul hC)).const_mul ((-sin θ / (2 * dd θ * Dm θ (hc θ))) ^ 2)).div_const 2)).sub
    ((((hS.mul hC).sub hid).const_mul ((1 / (2 * Dm θ (hc θ))) ^ 2)).div_const (2 * kappa3Sq θ))
  have hsq := C₀_sq_sub θ ξ
  unfold Qc
  refine H.congr_deriv ?_
  unfold Fc
  rw [C₀_neg', S₁_neg']
  set D := Dm θ (hc θ)
  set C := C₀ θ ξ
  set S := S₁ θ ξ
  set K := kappa3Sq θ
  set d := dd θ
  field_simp
  linear_combination (-(K * sin θ ^ 2 + d ^ 2)) * hsq

/-- The closed form of `∫_{-h}^{h} F(ξ) F(-ξ) dξ` at the matching root. -/
lemma integral_Fc_mul {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hK : kappa3Sq θ ≠ 0) :
    ∫ ξ in (-hc θ)..(hc θ), Fc θ ξ * Fc θ (-ξ) = FG θ (threePhaseAngle θ) := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hd := dd_ne hθ1 hθ2 hK
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Qc hK hd hD.ne' x)
    (by
      apply Continuous.intervalIntegrable
      have := continuous_Fc θ
      fun_prop)]
  have hsq := C₀_sq_sub θ (hc θ)
  have hKs := kappa3Sq_mul θ hs.ne'
  have eC : C₀ θ (hc θ) = (1 - dd θ * G1 θ (threePhaseAngle θ)) * Dm θ (hc θ) / sin θ := by
    rw [eq_div_iff hs.ne', mul_comm, C₀_hc hθ1 hθ2]
  unfold Qc
  rw [C₀_neg', S₁_neg', eC, S₁_hc hθ1 hθ2]
  rw [eC, S₁_hc hθ1 hθ2] at hsq
  unfold FG FGe
  rw [show θ / 2 - threePhaseAngle θ = hc θ from rfl]
  set D := Dm θ (hc θ)
  set g := G1 θ (threePhaseAngle θ)
  have eK : kappa3Sq θ = (cos θ ^ 2 - 1 / 4) / sin θ ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact hKs
  have hKne := hK
  rw [eK] at hsq hKne ⊢
  have hcs := sin_sq_add_cos_sq θ
  set h := hc θ
  unfold dd at hd hsq ⊢
  have h4 : 4 * cos θ ^ 2 - 1 ≠ 0 := by
    intro h; apply hKne; rw [show cos θ ^ 2 - 1 / 4 = (4 * cos θ ^ 2 - 1) / 4 by ring, h]; simp
  have h4' : cos θ ^ 2 * 4 - 1 ≠ 0 := by intro h; apply h4; linarith
  have h6 : 2 * cos θ + 1 ≠ 0 := by intro h; apply hd; linarith
  have h6' : -(cos θ * 2) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h8 : -(2 * cos θ) - 1 ≠ 0 := by intro h; apply h6; linarith
  have h9 : 1 + cos θ * 2 ≠ 0 := by intro h; apply h6; linarith
  have h10 : cos θ * 2 + 1 ≠ 0 := by intro h; apply h6; linarith
  field_simp
  field_simp at hsq
  linear_combination (-16 * cos θ * h * (2 * cos θ + 1)) * hsq

/-! ## Positivity of `F(ξ) F(-ξ)` -/

section Pos

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma C₀_pos_abs {ξ : ℝ} (hξ : |ξ| < π / 2) : 0 < C₀ θ ξ := by
  rcases le_total 0 ξ with h | h
  · rw [abs_of_nonneg h] at hξ; exact C₀_pos_small hθ1 hθ2 h hξ
  · rw [abs_of_nonpos h] at hξ
    rw [← C₀_neg']; exact C₀_pos_small hθ1 hθ2 (by linarith) hξ

lemma S₁_strictMonoOn : StrictMonoOn (S₁ θ) (Icc (-hc θ) (hc θ)) := by
  have hlt := hc_lt hθ1 hθ2
  have hpos := hc_pos hθ1 hθ2
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_S₁ θ).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_S₁ θ x).deriv]
  apply C₀_pos_abs hθ1 hθ2
  rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]

lemma C₀_le_of_pos (hK : 0 < kappa3Sq θ) {η : ℝ} (hη : η ∈ Icc (-hc θ) (hc θ)) :
    C₀ θ η ≤ C₀ θ (hc θ) := by
  have hs := sin_pos' hθ1 hθ2
  have hlt := hc_lt hθ1 hθ2
  have hm : MonotoneOn (C₀ θ) (Icc 0 (hc θ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_C₀ θ).continuousOn
      (fun x _ => (hasDerivAt_C₀ θ x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_C₀ θ x).deriv]
    exact (mul_pos hK (S₁_pos hs.ne' hx.1 (by linarith [hx.2, pi_pos]))).le
  have ha : |η| ∈ Icc 0 (hc θ) := ⟨abs_nonneg _, abs_le.2 ⟨hη.1, hη.2⟩⟩
  have e : C₀ θ η = C₀ θ |η| := by
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, C₀_neg']
  rw [e]
  exact hm ha ⟨(hc_pos hθ1 hθ2).le, le_rfl⟩ ha.2

lemma C₀_ge_of_neg (hK : kappa3Sq θ < 0) {η : ℝ} (hη : η ∈ Icc (-hc θ) (hc θ)) :
    C₀ θ (hc θ) ≤ C₀ θ η := by
  have hs := sin_pos' hθ1 hθ2
  have hlt := hc_lt hθ1 hθ2
  have hm : AntitoneOn (C₀ θ) (Icc 0 (hc θ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (continuous_C₀ θ).continuousOn
      (fun x _ => (hasDerivAt_C₀ θ x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_C₀ θ x).deriv]
    exact (mul_neg_of_neg_of_pos hK (S₁_pos hs.ne' hx.1 (by linarith [hx.2, pi_pos]))).le
  have ha : |η| ∈ Icc 0 (hc θ) := ⟨abs_nonneg _, abs_le.2 ⟨hη.1, hη.2⟩⟩
  have e : C₀ θ η = C₀ θ |η| := by
    rcases le_total 0 η with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, C₀_neg']
  rw [e]
  exact hm ha ⟨(hc_pos hθ1 hθ2).le, le_rfl⟩ ha.2

/-- `F > 0` on `(-h, h)` (the positivity behind Lemma 15.3.1). -/
lemma Fc_pos (hK : kappa3Sq θ ≠ 0) {η : ℝ} (hη : η ∈ Ioo (-hc θ) (hc θ)) : 0 < Fc θ η := by
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_hc_pos hθ1 hθ2
  have hd := dd_ne hθ1 hθ2 hK
  have hmem : -η ∈ Icc (-hc θ) (hc θ) := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  have hhc : hc θ ∈ Icc (-hc θ) (hc θ) := ⟨by linarith [hc_pos hθ1 hθ2], le_rfl⟩
  have hS : S₁ θ (-η) < S₁ θ (hc θ) :=
    S₁_strictMonoOn hθ1 hθ2 hmem hhc (by linarith [hη.1])
  have e : Fc θ η = (sin θ * (C₀ θ (hc θ) - C₀ θ (-η)) + dd θ * (S₁ θ (hc θ) - S₁ θ (-η))) /
      (2 * dd θ * Dm θ (hc θ)) := by
    unfold Fc
    rw [C₀_neg', S₁_neg']
    unfold Dm
    unfold Dm at hD
    field_simp
    ring
  have hKs := kappa3Sq_mul θ hs.ne'
  have hc5 : cos θ < 1 / 2 := by have := cos_neg' hθ1 hθ2; linarith
  -- `κ₃² s² = (1/2 - c) d`, so `d` has the sign of `κ₃²`.
  have hKd : kappa3Sq θ * sin θ ^ 2 = (1 / 2 - cos θ) * dd θ := by rw [hKs]; unfold dd; ring
  rw [e]
  rcases lt_or_gt_of_ne hK with hK' | hK'
  · have hdn : dd θ < 0 := by
      by_contra hc
      replace hc := not_lt.1 hc
      have : (1 / 2 - cos θ) * dd θ ≥ 0 := mul_nonneg (by linarith) hc
      have : kappa3Sq θ * sin θ ^ 2 < 0 := mul_neg_of_neg_of_pos hK' (by positivity)
      linarith
    have hC := C₀_ge_of_neg hθ1 hθ2 hK' hmem
    apply div_pos_of_neg_of_neg
    · nlinarith
    · nlinarith
  · have hdp : 0 < dd θ := by
      by_contra hc
      replace hc := not_lt.1 hc
      have : (1 / 2 - cos θ) * dd θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
      have : 0 < kappa3Sq θ * sin θ ^ 2 := mul_pos hK' (by positivity)
      linarith
    have hC := C₀_le_of_pos hθ1 hθ2 hK' hmem
    apply div_pos
    · nlinarith
    · positivity

/-- `∫_{-h}^{h} F(ξ) F(-ξ) dξ > 0`. -/
lemma FG_pos (hK : kappa3Sq θ ≠ 0) : 0 < FG θ (threePhaseAngle θ) := by
  rw [← integral_Fc_mul hθ1 hθ2 hK]
  have hpos := hc_pos hθ1 hθ2
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · apply Continuous.intervalIntegrable
    have := continuous_Fc θ
    fun_prop
  · intro x hx
    have hx' : -x ∈ Ioo (-hc θ) (hc θ) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact mul_pos (Fc_pos hθ1 hθ2 hK hx) (Fc_pos hθ1 hθ2 hK hx')
  · linarith

end Pos

/-! ## Theorem 13.6.1(e): `G₃` is strictly decreasing on `I₃` -/

lemma kappa3Sq_ne_of_ne {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hne : θ ≠ 2 * π / 3) :
    kappa3Sq θ ≠ 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  intro hK
  have h := kappa3Sq_mul θ hs.ne'
  rw [hK, zero_mul] at h
  have hc2 : cos θ = -(1 / 2) := by nlinarith
  apply hne
  apply injOn_cos ⟨by linarith [pi_pos], hθ2.le⟩
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  rw [hc2, cos_two_pi_div_three']

/-- Lemma 15.3.1: `G₃'(θ) = -s ∫_{-h}^{h} F(ξ) F(-ξ) dξ < 0` for `θ ≠ 2π/3`. -/
lemma deriv_G3_neg {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hne : θ ≠ 2 * π / 3) :
    deriv G3 θ < 0 := by
  have hK := kappa3Sq_ne_of_ne hθ1 hθ2 hne
  rw [(hasDerivAt_G3 hθ1 hθ2 hK).deriv]
  have := FG_pos hθ1 hθ2 hK
  have hs := sin_pos' hθ1 hθ2
  nlinarith

lemma strictAntiOn_G3_Icc {a b : ℝ} (ha : π / 2 < a) (hb : b < π)
    (hne : 2 * π / 3 ∉ Ioo a b) : StrictAntiOn G3 (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    (continuousOn_G3.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  intro x hx
  rw [interior_Icc] at hx
  exact deriv_G3_neg (by linarith [hx.1]) (by linarith [hx.2]) (fun h => hne (h ▸ hx))

/-- **Theorem 13.6.1(e)** (via Lemma 15.3.1): `G₃` is strictly decreasing on `I₃`. -/
theorem g3StrictAnti : G3StrictAnti := by
  have hL := mem_range_bounds (⟨le_rfl, arccos_le_arccos (by norm_num)⟩ :
    arccos (-(1 / 3)) ∈ threePhaseRange)
  have hR := mem_range_bounds θR_mem
  have h1 := strictAntiOn_G3_Icc hL.1 two_pi_div_three_mem.2 (fun h => (lt_irrefl _ h.2))
  have h2 := strictAntiOn_G3_Icc two_pi_div_three_mem.1 hR.2.1 (fun h => (lt_irrefl _ h.1))
  have H := h1.union h2 (isGreatest_Icc arccos_third_lt.le) (isLeast_Icc two_pi_div_three_lt.le)
  rwa [Icc_union_Icc_eq_Icc arccos_third_lt.le two_pi_div_three_lt.le] at H

end ThreePhaseMatch

end AngledSofa
