import SofaProof.Paper.Ch11PartialFunctional

/-!
# Theorem 8.3.4 (Concavity)

Fix `0 < ω ≤ θ < π/2` and `ε = θ − ω`, `k = cot θ`. The functional (8.5),
`Φ(a, b) = ½ ∫_0^ω (a² − a'² + b² − b'² − q × q') + (k/2)(a(0)² + b(ω)²) + tan(ε/2)`,
is `FnP.PhiP θ ω`. Since the inner corner `q` is affine in the supports, the expansion (8.6)
`Φ(z₀ + L) = Φ(z₀) + DΦ(z₀)[L] + Φ₂(L)` is exact (`thm834_expand`), with the linear part
`thm834DPhi` and the quadratic part `thm834Phi2`. The quadratic part is
`Φ₂(L) = ½ ∫_0^ω (x² − x'² + y² − y'² − w × w') + (k/2)(x(0)² + y(ω)²)`, where the corner
displacement is `w = x u_α + z v_α`, `z = (y − c x)/s`. In support data,
`w × w' = x² + x z' − z x' + z²`, which is `Fn.crossX θ (x + 1) (y + 1) x' y'`.

**Theorem 8.3.4** (`thm834`): for every `L = (x, y) ∈ 𝒟₀`, that is, Lipschitz `x, y` on
`[0, ω]` with `x(ω) = y(0) = 0`,
`Φ₂(L) = −½ ∫_0^ω (f_L² + m_L²) dt`, `f_L = (y − c x)/s − x'`, `m_L = y cot(t + ε) − y'`.

The proof is the one in the paper. Lemma 8.3.3 (8.7) gives
`x'² − x² + w × w' = f_L² + (x z)'`, and (8.8) with `D = sin(t + ε)` gives
`y'² − y² = m_L² + (cot(t + ε) y²)'`. The boundary terms are `[x z]_0^ω = k x(0)²` and
`[cot(t + ε) y²]_0^ω = k y(ω)²`. The case `ε = 0` is included: there `cot(t + ε)` is singular
at `t = 0`, but `|y cot t| ≤ Lip(y)` because `y(0) = 0`, and the fundamental theorem of
calculus is applied with a singular left endpoint (`Fn.integral_eq_sub_of_ac_Ioc`).

Lipschitz functions are taken on all of `ℝ`. A Lipschitz function on `[0, ω]` extends to one
on `ℝ`, and only its values on `[0, ω]` enter, so this loses no generality.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set MeasureTheory Filter Topology intervalIntegral
open AngledSofa.Acute
open scoped Interval

/-- The quadratic integrand `x² − x'² + y² − y'² − w × w'` of `Φ₂`. Here
`w × w' = Fn.crossX θ (x + 1) (y + 1) x' y' = x² + x z' − z x' + z²`, `z = (y − c x)/s`. -/
def thm834Q2 (θ x y xp yp : ℝ) : ℝ :=
  x ^ 2 - xp ^ 2 + y ^ 2 - yp ^ 2 - Fn.crossX θ (x + 1) (y + 1) xp yp

/-- The quadratic part `Φ₂(L)` of the expansion (8.6), `L = (x, y)`. -/
def thm834Phi2 (θ ω : ℝ) (x y : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..ω, thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t)) +
    cos θ / sin θ / 2 * (x 0 ^ 2 + y ω ^ 2)

/-- The linear integrand of `DΦ(z₀)[L]`, `z₀ = (a, b)`, `L = (x, y)`. -/
def thm834Lin (θ a b ap bp x y xp yp : ℝ) : ℝ :=
  2 * a * x - 2 * ap * xp + 2 * b * y - 2 * bp * yp -
    (2 * (a - 1) * x + (a - 1) * ((yp - cos θ * xp) / sin θ) +
      x * ((bp - cos θ * ap) / sin θ) - Fn.kapA θ a b * xp -
      (y - cos θ * x) / sin θ * ap + 2 * Fn.kapA θ a b * ((y - cos θ * x) / sin θ))

/-- The linear part `DΦ(z₀)[L]` of the expansion (8.6). -/
def thm834DPhi (θ ω : ℝ) (a b x y : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ t in (0 : ℝ)..ω,
      thm834Lin θ (a t) (b t) (deriv a t) (deriv b t) (x t) (y t) (deriv x t) (deriv y t)) +
    cos θ / sin θ * (a 0 * x 0 + b ω * y ω)

/-- `f_L = (y − c x)/s − x'`. -/
def thm834fL (θ : ℝ) (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (y t - cos θ * x t) / sin θ - deriv x t

/-- `m_L = y cot(t + ε) − y'`, `ε = θ − ω`. -/
def thm834mL (θ ω : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  y t * FnP.cotE θ ω t - deriv y t

/-- The integrand of (8.5) expands exactly into constant, linear and quadratic parts. -/
theorem thm834_lagr_expand (θ a b ap bp x y xp yp : ℝ) :
    Fn.lagr θ (a + x) (b + y) (ap + xp) (bp + yp) =
      Fn.lagr θ a b ap bp + thm834Lin θ a b ap bp x y xp yp + thm834Q2 θ x y xp yp := by
  simp only [Fn.lagr, Fn.crossX, Fn.kapA, thm834Lin, thm834Q2]
  ring

/-- The quadratic part is homogeneous of degree two. -/
theorem thm834Q2_smul (θ r x y xp yp : ℝ) :
    thm834Q2 θ (r * x) (r * y) (r * xp) (r * yp) = r ^ 2 * thm834Q2 θ x y xp yp := by
  simp only [thm834Q2, Fn.crossX, Fn.kapA]
  ring

/-- A function `G(t, p(t), q(t), r(t), w(t))` with `G` continuous and `p, q, r, w` measurable
and bounded on `[0, ω]` is integrable on `[0, ω]`. -/
theorem thm834_intervalIntegrable {ω : ℝ} (hω : 0 ≤ ω) (G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (hG : Continuous G) {p q r w : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hr : Measurable r) (hw : Measurable w) (M : ℝ) (hpM : ∀ t ∈ Icc 0 ω, |p t| ≤ M)
    (hqM : ∀ t ∈ Icc 0 ω, |q t| ≤ M) (hrM : ∀ t ∈ Icc 0 ω, |r t| ≤ M)
    (hwM : ∀ t ∈ Icc 0 ω, |w t| ≤ M) :
    IntervalIntegrable (fun t => G (t, p t, q t, r t, w t)) volume 0 ω := by
  have hK : IsCompact (Icc 0 ω ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ (Icc (-M) M ×ˢ
      Icc (-M) M)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hω]
  refine IntegrableOn.of_bound measure_Icc_lt_top ?_ C ?_
  · exact (hG.measurable.comp
      (measurable_id.prodMk (hp.prodMk (hq.prodMk (hr.prodMk hw))))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun t ht =>
      hC _ ⟨ht, abs_le.1 (hpM t ht), abs_le.1 (hqM t ht), abs_le.1 (hrM t ht),
        abs_le.1 (hwM t ht)⟩

theorem thm834_abs_deriv_le {f : ℝ → ℝ} {L : NNReal} (hf : LipschitzWith L f) {M : ℝ}
    (hM : (L : ℝ) ≤ M) (t : ℝ) : |deriv f t| ≤ M := by
  have := norm_deriv_le_of_lipschitz (x₀ := t) hf
  rw [Real.norm_eq_abs] at this
  linarith

/-- **Equation (8.6)**: the expansion `Φ(z₀ + L) = Φ(z₀) + DΦ(z₀)[L] + Φ₂(L)` is exact, for
all Lipschitz `z₀ = (a, b)` and `L = (x, y)`. -/
theorem thm834_expand {θ ω : ℝ} (hω : 0 ≤ ω) {a b x y : ℝ → ℝ} {La Lb Lx Ly : NNReal}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) (hx : LipschitzWith Lx x)
    (hy : LipschitzWith Ly y) :
    FnP.PhiP θ ω (fun t => a t + x t) (fun t => b t + y t) =
      FnP.PhiP θ ω a b + thm834DPhi θ ω a b x y + thm834Phi2 θ ω x y := by
  have hac := ha.continuous
  have hbc := hb.continuous
  have hxc := hx.continuous
  have hyc := hy.continuous
  set M : ℝ := La + Lb + Lx + Ly
  have h0a := La.2; have h0b := Lb.2; have h0x := Lx.2; have h0y := Ly.2
  have hda : ∀ t ∈ Icc 0 ω, |deriv a t| ≤ M := fun t _ =>
    thm834_abs_deriv_le ha (by simp only [M]; linarith) t
  have hdb : ∀ t ∈ Icc 0 ω, |deriv b t| ≤ M := fun t _ =>
    thm834_abs_deriv_le hb (by simp only [M]; linarith) t
  have hdx : ∀ t ∈ Icc 0 ω, |deriv x t| ≤ M := fun t _ =>
    thm834_abs_deriv_le hx (by simp only [M]; linarith) t
  have hdy : ∀ t ∈ Icc 0 ω, |deriv y t| ≤ M := fun t _ =>
    thm834_abs_deriv_le hy (by simp only [M]; linarith) t
  have i1 : IntervalIntegrable (fun t => Fn.lagr θ (a t) (b t) (deriv a t) (deriv b t))
      volume 0 ω :=
    thm834_intervalIntegrable hω
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => Fn.lagr θ (a p.1) (b p.1) p.2.1 p.2.2.1)
      (by unfold Fn.lagr Fn.crossX Fn.kapA; fun_prop) (measurable_deriv a) (measurable_deriv b)
      (measurable_deriv x) (measurable_deriv y) M hda hdb hdx hdy
  have i2 : IntervalIntegrable (fun t => thm834Lin θ (a t) (b t) (deriv a t) (deriv b t) (x t)
      (y t) (deriv x t) (deriv y t)) volume 0 ω :=
    thm834_intervalIntegrable hω
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => thm834Lin θ (a p.1) (b p.1) p.2.1 p.2.2.1 (x p.1) (y p.1)
        p.2.2.2.1 p.2.2.2.2)
      (by unfold thm834Lin Fn.kapA; fun_prop) (measurable_deriv a) (measurable_deriv b)
      (measurable_deriv x) (measurable_deriv y) M hda hdb hdx hdy
  have i3 : IntervalIntegrable (fun t => thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t))
      volume 0 ω :=
    thm834_intervalIntegrable hω
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ => thm834Q2 θ (x p.1) (y p.1) p.2.2.2.1 p.2.2.2.2)
      (by unfold thm834Q2 Fn.crossX Fn.kapA; fun_prop) (measurable_deriv a) (measurable_deriv b)
      (measurable_deriv x) (measurable_deriv y) M hda hdb hdx hdy
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) ω →
      Fn.lagr θ (a t + x t) (b t + y t) (deriv (fun t => a t + x t) t)
        (deriv (fun t => b t + y t) t) =
      Fn.lagr θ (a t) (b t) (deriv a t) (deriv b t) +
        thm834Lin θ (a t) (b t) (deriv a t) (deriv b t) (x t) (y t) (deriv x t) (deriv y t) +
        thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t) := by
    filter_upwards [ha.ae_differentiableAt, hb.ae_differentiableAt, hx.ae_differentiableAt,
      hy.ae_differentiableAt] with t h1 h2 h3 h4 _
    rw [deriv_fun_add h1 h3, deriv_fun_add h2 h4]
    exact thm834_lagr_expand θ _ _ _ _ _ _ _ _
  simp only [FnP.PhiP, thm834DPhi, thm834Phi2]
  rw [integral_congr_ae hae, integral_add (i1.add i2) i3, integral_add i1 i2]
  ring

/-- **Theorem 8.3.4 (Concavity).** Let `0 < ω ≤ θ < π/2`, `ε = θ − ω`. For every
`L = (x, y) ∈ 𝒟₀`, that is, Lipschitz `x, y` with `x(ω) = y(0) = 0`,
`Φ₂(L) = −½ ∫_0^ω (f_L² + m_L²) dt`, with `f_L = (y − c x)/s − x'` and
`m_L = y cot(t + ε) − y'`. The case `ε = 0` is included. -/
theorem thm834 {θ ω : ℝ} (hω0 : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π / 2) {x y : ℝ → ℝ}
    {Lx Ly : NNReal} (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hxω : x ω = 0)
    (hy0 : y 0 = 0) :
    thm834Phi2 θ ω x y =
      -(1 / 2) * ∫ t in (0 : ℝ)..ω, (thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2) := by
  have hxc := hx.continuous
  have hyc := hy.continuous
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  set C : ℝ → ℝ := FnP.cotE θ ω with hCdef
  have hsin : ∀ t, 0 < t → t ≤ ω → 0 < sin (t + (θ - ω)) := fun t h1 h2 =>
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have h0y := Ly.2
  have h0x := Lx.2
  -- `|y(t)| ≤ Lip(y) t` and `|y(t) cot(t + ε)| ≤ Lip(y)` on `[0, ω]`.
  have hyt : ∀ t ∈ Icc 0 ω, |y t| ≤ Ly * t := fun t ht => by
    have := hy.dist_le_mul t 0
    rw [Real.dist_eq, Real.dist_eq, hy0, sub_zero, sub_zero, abs_of_nonneg ht.1] at this
    exact this
  have hyC : ∀ t ∈ Icc 0 ω, |y t * C t| ≤ Ly := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst h; simp [hy0]
    · have hlt : t + (θ - ω) < π / 2 := by linarith [ht.2]
      obtain ⟨h1, h2⟩ := Fn.mul_cot_le (by linarith : 0 < t + (θ - ω)) hlt
      have hcn : 0 ≤ C t := by
        have hcos : 0 < cos (t + (θ - ω)) := cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
        simp only [hCdef, FnP.cotE]
        exact (div_pos hcos (hsin t h ht.2)).le
      have hCt : C t = cos (t + (θ - ω)) / sin (t + (θ - ω)) := rfl
      rw [abs_mul, abs_of_nonneg hcn]
      calc |y t| * C t ≤ Ly * t * C t := mul_le_mul_of_nonneg_right (hyt t ht) hcn
        _ ≤ Ly * (t + (θ - ω)) * C t := by
            apply mul_le_mul_of_nonneg_right _ hcn
            exact mul_le_mul_of_nonneg_left (by linarith) h0y
        _ = Ly * ((t + (θ - ω)) * C t) := by ring
        _ ≤ Ly * 1 := by rw [hCt]; exact mul_le_mul_of_nonneg_left h2 h0y
        _ = Ly := mul_one _
  set M : ℝ := Lx + Ly
  have hdx : ∀ t ∈ Icc 0 ω, |deriv x t| ≤ M := fun t _ =>
    thm834_abs_deriv_le hx (by simp only [M]; linarith) t
  have hdy : ∀ t ∈ Icc 0 ω, |deriv y t| ≤ M := fun t _ =>
    thm834_abs_deriv_le hy (by simp only [M]; linarith) t
  have hwM : ∀ t ∈ Icc 0 ω, |y t * C t| ≤ M := fun t ht => by
    have := hyC t ht; simp only [M]; linarith
  have hwm : Measurable fun t => y t * C t := by
    simp only [hCdef, FnP.cotE]
    exact hyc.measurable.mul ((continuous_cos.comp (continuous_add_const _)).measurable.div
      (continuous_sin.comp (continuous_add_const _)).measurable)
  -- Integrability.
  have iQ : IntervalIntegrable (fun t => thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t))
      volume 0 ω :=
    Fn.intervalIntegrable_of_bdd hω0.le
      (fun p : ℝ × ℝ × ℝ × ℝ => thm834Q2 θ (x p.1) (y p.1) p.2.1 p.2.2.1)
      (by unfold thm834Q2 Fn.crossX Fn.kapA; fun_prop) (measurable_deriv x) (measurable_deriv y)
      hwm M hdx hdy hwM
  have iF : IntervalIntegrable (fun t => thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2)
      volume 0 ω :=
    Fn.intervalIntegrable_of_bdd hω0.le
      (fun p : ℝ × ℝ × ℝ × ℝ =>
        ((y p.1 - cos θ * x p.1) / sin θ - p.2.1) ^ 2 + (p.2.2.2 - p.2.2.1) ^ 2)
      (by fun_prop) (measurable_deriv x) (measurable_deriv y) hwm M hdx hdy hwM
  have iQn : IntervalIntegrable (fun t => -thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t))
      volume 0 ω := iQ.neg
  -- The boundary function `x z + cot(t + ε) y²`.
  set Bq : ℝ → ℝ := fun t => x t * ((y t - cos θ * x t) / sin θ) + C t * (y t * y t)
    with hBq
  set g : ℝ → ℝ := fun t => -thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t) -
    (thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2) with hg
  have hftc : ∫ t in (0 : ℝ)..ω, g t = Bq ω - Bq 0 := by
    refine Fn.integral_eq_sub_of_ac_Ioc hω0 ?_ ?_ ?_ (iQn.sub iF)
    · -- continuity at the (possibly singular) left endpoint
      have hz : Tendsto (fun t => x t * ((y t - cos θ * x t) / sin θ)) (𝓝[Ioc 0 ω] 0)
          (𝓝 (x 0 * ((y 0 - cos θ * x 0) / sin θ))) :=
        ((hxc.mul ((hyc.sub (hxc.const_mul _)).div_const _)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hc : Tendsto (fun t => C t * (y t * y t)) (𝓝[Ioc 0 ω] 0) (𝓝 0) := by
        have hyl : Tendsto (fun t => Ly * |y t|) (𝓝[Ioc 0 ω] 0) (𝓝 0) := by
          have hcl : Continuous fun t => (Ly : ℝ) * |y t| := by fun_prop
          have := (hcl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioc 0 ω))
          simpa [hy0] using this
        refine squeeze_zero_norm' ?_ hyl
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [Real.norm_eq_abs, show C t * (y t * y t) = (y t * C t) * y t by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (hyC t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
      have := hz.add hc
      rw [add_zero] at this
      change Tendsto Bq _ _
      convert this using 2
      simp [hBq, hy0]
    · intro e he
      have hc1 : AbsolutelyContinuousOnInterval (fun t => C t) e ω := by
        refine ContDiffOn.absolutelyContinuousOnInterval ?_
        simp only [hCdef, FnP.cotE]
        refine (show ContDiff ℝ 1 fun t => cos (t + (θ - ω)) by fun_prop).contDiffOn.div
          (show ContDiff ℝ 1 fun t => sin (t + (θ - ω)) by fun_prop).contDiffOn fun t ht => ?_
        rw [uIcc_of_le he.2.le] at ht
        exact (hsin t (he.1.trans_le ht.1) ht.2).ne'
      have hxa : AbsolutelyContinuousOnInterval x e ω :=
        (hx.lipschitzOnWith (s := uIcc e ω)).absolutelyContinuousOnInterval
      have hya : AbsolutelyContinuousOnInterval y e ω :=
        (hy.lipschitzOnWith (s := uIcc e ω)).absolutelyContinuousOnInterval
      have := (hxa.fun_mul ((hya.fun_sub (hxa.const_mul (cos θ))).const_mul (sin θ)⁻¹)).fun_add
        (hc1.fun_mul (hya.fun_mul hya))
      have e : Bq = fun i => x i * ((sin θ)⁻¹ * (y i - cos θ * x i)) + C i * (y i * y i) := by
        funext t; simp only [hBq]; ring
      rw [e]; exact this
    · filter_upwards [hx.ae_differentiableAt, hy.ae_differentiableAt] with t h1 h2 ht
      have hxd := h1.hasDerivAt
      have hyd := h2.hasDerivAt
      have hCd : HasDerivAt C (-(1 + C t ^ 2)) t :=
        FnP.hasDerivAt_cotE (hsin t ht.1 ht.2.le).ne'
      have := (hxd.mul ((hyd.sub (hxd.const_mul (cos θ))).div_const (sin θ))).add
        (hCd.mul (hyd.mul hyd))
      refine this.congr_deriv ?_
      simp only [hg, thm834Q2, Fn.crossX, Fn.kapA, thm834fL, thm834mL, ← hCdef, Pi.sub_apply,
        Pi.mul_apply]
      ring
  have hint : ∫ t in (0 : ℝ)..ω, g t =
      -(∫ t in (0 : ℝ)..ω, thm834Q2 θ (x t) (y t) (deriv x t) (deriv y t)) -
        ∫ t in (0 : ℝ)..ω, (thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2) := by
    simp only [hg]
    rw [integral_sub iQn iF, intervalIntegral.integral_neg]
  have hCω : C ω = cos θ / sin θ := by
    simp only [hCdef, FnP.cotE, show ω + (θ - ω) = θ by ring]
  have hBω : Bq ω = cos θ / sin θ * (y ω * y ω) := by
    simp only [hBq, hxω, hCω]; ring
  have hB0 : Bq 0 = -(cos θ / sin θ) * (x 0 * x 0) := by
    simp only [hBq, hy0]; ring
  unfold thm834Phi2
  have key := hftc.symm.trans hint
  rw [hBω, hB0] at key
  linear_combination (1 / 2 : ℝ) * key

/-- **Theorem 8.3.4**, consequence: `Φ₂ ≤ 0` on `𝒟₀`, so `Φ` is concave on `𝒟`. -/
theorem thm834_nonpos {θ ω : ℝ} (hω0 : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π / 2) {x y : ℝ → ℝ}
    {Lx Ly : NNReal} (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y) (hxω : x ω = 0)
    (hy0 : y 0 = 0) : thm834Phi2 θ ω x y ≤ 0 := by
  rw [thm834 hω0 hωθ hθ hx hy hxω hy0]
  have : 0 ≤ ∫ t in (0 : ℝ)..ω, (thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2) :=
    intervalIntegral.integral_nonneg hω0.le fun t _ => by positivity
  linarith

/-- **Theorem 8.3.4** with (8.6): for Lipschitz `z₀ = (a, b)` and `L = (x, y) ∈ 𝒟₀`,
`Φ(z₀ + L) = Φ(z₀) + DΦ(z₀)[L] − ½ ∫_0^ω (f_L² + m_L²)`. -/
theorem thm834_expand_eq {θ ω : ℝ} (hω0 : 0 < ω) (hωθ : ω ≤ θ) (hθ : θ < π / 2)
    {a b x y : ℝ → ℝ} {La Lb Lx Ly : NNReal} (ha : LipschitzWith La a)
    (hb : LipschitzWith Lb b) (hx : LipschitzWith Lx x) (hy : LipschitzWith Ly y)
    (hxω : x ω = 0) (hy0 : y 0 = 0) :
    FnP.PhiP θ ω (fun t => a t + x t) (fun t => b t + y t) =
      FnP.PhiP θ ω a b + thm834DPhi θ ω a b x y -
        (1 / 2) * ∫ t in (0 : ℝ)..ω, (thm834fL θ x y t ^ 2 + thm834mL θ ω y t ^ 2) := by
  rw [thm834_expand hω0.le ha hb hx hy, thm834 hω0 hωθ hθ hx hy hxω hy0]
  ring

end AngledSofa.Paper
