import SofaProof.Acute.OnePhaseBound
import SofaProof.Acute.Functional
import SofaProof.Acute.Uniq2Rigid
import SofaProof.OnePhase.Basic

/-!
# The equality case of the one-phase bound (Theorem 8.4.5(b), `OnePhaseRigid`)

For `0 < θ < π/2` and a θ-cap `K` with support data `a = h_K ∘ α`, `b = h_K ∘ β`, the exact
identity of Theorem 8.4.5(a) (`Fn.Phi_eq`, with `Qone_eq_Phi`) reads

  `Q(K) = A₁(θ) − ½ ∫_0^θ (f_L² + m_L²) dt`,  `L = (x, y) = (a − a*, b − b*)`.

If `Q(K) = A₁(θ)`, then `f_L = m_L = 0` almost everywhere. This file proves:

* `Fn.yD_eq_of_mL`, `Fn.xD_eq_of_fL`: **Lemma 8.4.4** with `a = 0`, `m = b = θ` (the case used in
  the proof of Theorem 8.4.5(b)): the Lipschitz solutions of `y' = y cot t` with `y(0) = 0`, and
  of `x' = (y − c x)/s` with `x(θ) = 0`, are `y = C sin t`, `x = −C sin(θ − t)`. Both are
  proved for absolutely continuous data, via the integrating factors `1/sin t` and `e^{kt}`;
* `Fn.squares_ae_zero`: `Φ(a, b) = A₁(θ)` forces `f_L = m_L = 0` a.e.;
* `OnePhase.Y_inner_u_al`, `OnePhase.Y_inner_u_be`: the support data of the stationary cap
  `K_θ` (Proposition 8.4.1, spec frame) are `a* + τ sin(θ − t)` and `b* − τ sin t`, i.e. the
  data `(a*, b*)` of `Functional.lean` translated by `(τ, 0)`;
* `onePhaseRigid : OnePhaseRigid`: **Theorem 8.4.5(b)** in sofa form: a θ-cap with
  `Q(K) = A₁(θ)` is a horizontal translate of `K_θ`, and `K ∖ N(K) = S_θ + (v, 0)`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace Fn

variable {θ : ℝ} {a b : ℝ → ℝ}

/-- A Lipschitz function shifted by a `C¹` function is absolutely continuous. -/
theorem ac_of_lipschitz {L : NNReal} {f g : ℝ → ℝ} (hf : LipschitzWith L f)
    (hg : ContDiff ℝ 1 g) (s t : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => f x - 1 - g x) s t :=
  ((hf.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval.fun_sub
    contDiffOn_const.absolutelyContinuousOnInterval).fun_sub
    hg.contDiffOn.absolutelyContinuousOnInterval

/-- An absolutely continuous function whose derivative vanishes almost everywhere on
`(s, t)` takes the same values at `s` and `t`. -/
theorem eq_of_ac_deriv_zero {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ x, x ∈ Ioo s t → HasDerivAt f 0 x) : f s = f t := by
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by rw [ae_iff]; simp
  have h := hf.integral_deriv_eq_sub
  have h0 : ∫ x in s..t, deriv f x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℝ)) ?_]
    · simp
    rw [uIoc_of_le hst]
    filter_upwards [hd, hne] with x hx hxt hx'
    exact (hx ⟨hx'.1, lt_of_le_of_ne hx'.2 hxt⟩).deriv
  linarith

/-- **Lemma 8.4.4** (`a = 0`, `m = b = θ`), the `y`-part: if `m_L = y cot t − y' = 0` a.e. and
`b(0) = 1`, then `y = C sin t` on `[0, θ]`, `C = y(θ)/sin θ`. -/
theorem yD_eq_of_mL (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {Lb : NNReal} (hb : LipschitzWith Lb b)
    (hb1 : b 0 = 1) (hm : ∀ᵐ t, t ∈ Ioo 0 θ → mL θ b t = 0) :
    ∀ t ∈ Icc 0 θ, yD θ b t = yD θ b θ / sin θ * sin t := by
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩).ne'
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h; simp [yD, hb1, Bs_zero hc]
  have hsin : ∀ x ∈ Icc t θ, 0 < sin x := fun x hx =>
    sin_pos_of_pos_of_lt_pi (h.trans_le hx.1) (by linarith [hx.2, pi_pos])
  set z : ℝ → ℝ := fun x => yD θ b x * (sin x)⁻¹ with hz
  have hac : AbsolutelyContinuousOnInterval z t θ := by
    have h1 : AbsolutelyContinuousOnInterval (yD θ b) t θ := ac_of_lipschitz hb contDiff_Bs t θ
    have h2 : AbsolutelyContinuousOnInterval (fun x => (sin x)⁻¹) t θ := by
      refine ContDiffOn.absolutelyContinuousOnInterval ?_
      refine contDiff_sin.contDiffOn.inv fun x hx => ?_
      rw [uIcc_of_le ht.2] at hx
      exact (hsin x hx).ne'
    exact h1.fun_mul h2
  have hd : ∀ᵐ x, x ∈ Ioo t θ → HasDerivAt z 0 x := by
    filter_upwards [hm, hb.ae_differentiableAt] with x hmx hbx hx
    have hx0 : x ∈ Ioo 0 θ := ⟨h.trans hx.1, hx.2⟩
    have hs : sin x ≠ 0 := (hsin x ⟨hx.1.le, hx.2.le⟩).ne'
    have hy : HasDerivAt (yD θ b) (deriv b x - Bsd θ x) x :=
      (hbx.hasDerivAt.sub_const 1).sub (hasDerivAt_Bs (θ := θ) x)
    refine (hy.mul ((hasDerivAt_sin x).inv hs)).congr_deriv ?_
    have := hmx hx0
    simp only [mL] at this
    simp only [Pi.inv_apply]
    field_simp
    field_simp at this
    linear_combination -this
  have := eq_of_ac_deriv_zero ht.2 hac hd
  simp only [hz] at this
  field_simp [(hsin t ⟨le_rfl, ht.2⟩).ne', hsθ.ne'] at this ⊢
  linarith

/-- **Lemma 8.4.4** (`a = 0`, `m = b = θ`), the `x`-part: if `y = C sin t`,
`f_L = (y − c x)/s − x' = 0` a.e. and `a(θ) = 1`, then `x = −C sin(θ − t)` on `[0, θ]`. -/
theorem xD_eq_of_fL (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {La : NNReal} (ha : LipschitzWith La a)
    (ha1 : a θ = 1) (C : ℝ) (hy : ∀ t ∈ Icc 0 θ, yD θ b t = C * sin t)
    (hf : ∀ᵐ t, t ∈ Ioo 0 θ → fL θ a b t = 0) :
    ∀ t ∈ Icc 0 θ, xD θ a t = -(C * sin (θ - t)) := by
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩).ne'
  have hsθ : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])).ne'
  intro t ht
  set k := cos θ / sin θ
  set e : ℝ → ℝ := fun x => (xD θ a x + C * sin (θ - x)) * exp (k * x) with he
  have hac : AbsolutelyContinuousOnInterval e t θ := by
    have h1 : AbsolutelyContinuousOnInterval (xD θ a) t θ := ac_of_lipschitz ha contDiff_As t θ
    have h2 : AbsolutelyContinuousOnInterval (fun x => C * sin (θ - x)) t θ :=
      (by fun_prop : ContDiff ℝ 1 fun x => C * sin (θ - x)).contDiffOn.absolutelyContinuousOnInterval
    have h3 : AbsolutelyContinuousOnInterval (fun x => exp (k * x)) t θ :=
      (by fun_prop : ContDiff ℝ 1 fun x => exp (k * x)).contDiffOn.absolutelyContinuousOnInterval
    exact (h1.fun_add h2).fun_mul h3
  have hd : ∀ᵐ x, x ∈ Ioo t θ → HasDerivAt e 0 x := by
    filter_upwards [hf, ha.ae_differentiableAt] with x hfx hax hx
    have hx0 : x ∈ Ioo 0 θ := ⟨ht.1.trans_lt hx.1, hx.2⟩
    have hxd : HasDerivAt (xD θ a) (deriv a x - Asd θ x) x :=
      (hax.hasDerivAt.sub_const 1).sub (hasDerivAt_As (θ := θ) x)
    have hsd : HasDerivAt (fun x => C * sin (θ - x)) (C * (cos (θ - x) * (-1))) x :=
      ((((hasDerivAt_id x).const_sub θ).sin).const_mul C)
    have hed : HasDerivAt (fun x => exp (k * x)) (exp (k * x) * k) x :=
      ((hasDerivAt_id x).const_mul k).exp.congr_deriv (by simp only [id]; ring)
    refine ((hxd.add hsd).mul hed).congr_deriv ?_
    have h0 := hfx hx0
    simp only [fL, hy x (Ioo_subset_Icc_self hx0)] at h0
    have hss : sin x = sin θ * cos (θ - x) - cos θ * sin (θ - x) := by
      rw [← sin_sub]; ring_nf
    have hdx : deriv a x - Asd θ x = (C * sin x - cos θ * xD θ a x) / sin θ := by
      linarith
    simp only [Pi.add_apply]
    rw [hdx]
    have hk : k * sin θ = cos θ := by simp only [k]; field_simp
    have : (C * sin x - cos θ * xD θ a x) / sin θ + C * (cos (θ - x) * -1) +
        (xD θ a x + C * sin (θ - x)) * k = 0 := by
      field_simp
      linear_combination C * hss + (xD θ a x + C * sin (θ - x)) * hk
    linear_combination exp (k * x) * this
  have := eq_of_ac_deriv_zero ht.2 hac hd
  simp only [he, xD, ha1, As_self hc, sub_self, sin_zero, mul_zero, add_zero, zero_mul] at this
  have hpos := exp_pos (k * t)
  have : xD θ a t + C * sin (θ - t) = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · simpa [xD] using h
    · exact absurd h hpos.ne'
  linarith

/-- The integrand of the defect in Theorem 8.4.5(a) is integrable. -/
theorem intervalIntegrable_squares (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {La Lb : NNReal}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) (hb1 : b 0 = 1) :
    IntervalIntegrable (fun t => fL θ a b t ^ 2 + mL θ b t ^ 2) volume 0 θ := by
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩).ne'
  have hac := ha.continuous
  have hbc := hb.continuous
  have hAs : Continuous (As θ) := continuous_As
  have hAsd : Continuous (Asd θ) := continuous_Asd
  have hBs : Continuous (Bs θ) := continuous_Bs
  have hBsd : Continuous (Bsd θ) := continuous_Bsd
  have hxc : Continuous (xD θ a) := by unfold xD; fun_prop
  have hyc : Continuous (yD θ b) := by unfold yD; fun_prop
  obtain ⟨K, hK0, hyK⟩ := abs_yD_le hθ0.le hc hb hb1
  have hw := abs_yD_cot_le hθ1 hK0 hyK
  have hwm : Measurable fun t => yD θ b t * (cos t / sin t) :=
    hyc.measurable.mul (continuous_cos.measurable.div continuous_sin.measurable)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = La + Lb + K := ⟨_, rfl⟩
  have hda : ∀ t ∈ Icc 0 θ, |deriv a t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) ha
    rw [Real.norm_eq_abs] at this
    have := Lb.2; linarith
  have hdb : ∀ t ∈ Icc 0 θ, |deriv b t| ≤ M := fun t _ => by
    have := norm_deriv_le_of_lipschitz (x₀ := t) hb
    rw [Real.norm_eq_abs] at this
    have := La.2; linarith
  have hwM : ∀ t ∈ Icc 0 θ, |yD θ b t * (cos t / sin t)| ≤ M := fun t ht => by
    have := hw t ht
    have := La.2; have := Lb.2; linarith
  exact intervalIntegrable_of_bdd hθ0.le
    (fun p : ℝ × ℝ × ℝ × ℝ =>
      ((yD θ b p.1 - cos θ * xD θ a p.1) / sin θ - (p.2.1 - Asd θ p.1)) ^ 2 +
        (p.2.2.2 - (p.2.2.1 - Bsd θ p.1)) ^ 2)
    (by fun_prop) (measurable_deriv a) (measurable_deriv b) hwm M hda hdb hwM

/-- **Theorem 8.4.5(b)**, first step: `Φ(a, b) = A₁(θ)` forces `f_L = m_L = 0` a.e. -/
theorem squares_ae_zero (hθ0 : 0 < θ) (hθ1 : θ < π / 2) {La Lb : NNReal}
    (ha : LipschitzWith La a) (hb : LipschitzWith Lb b) (ha1 : a θ = 1) (hb1 : b 0 = 1)
    (h : Phi θ a b = A1val θ) : ∀ᵐ t, t ∈ Ioo 0 θ → fL θ a b t = 0 ∧ mL θ b t = 0 := by
  rw [Phi_eq hθ0 hθ1 ha hb ha1 hb1] at h
  have hI : ∫ t in (0 : ℝ)..θ, (fL θ a b t ^ 2 + mL θ b t ^ 2) = 0 := by linarith
  rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hθ0.le
    (ae_of_all _ fun t => by positivity) (intervalIntegrable_squares hθ0 hθ1 ha hb hb1),
    EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hI
  filter_upwards [hI] with t ht ht'
  have h2 : fL θ a b t ^ 2 + mL θ b t ^ 2 = 0 := ht (Ioo_subset_Ioc_self ht')
  have h3 := sq_nonneg (fL θ a b t)
  have h4 := sq_nonneg (mL θ b t)
  exact ⟨pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith)⟩

end Fn

end AngledSofa.Acute

namespace AngledSofa.OnePhase

open Real

variable {θ : ℝ}

/-- **Proposition 8.4.1** in support data: `h_{K_θ}(α(t)) = y(t) · u_α(t) = a*(t) + τ sin(θ − t)`
(spec frame, translated by `(τ, 0)` from the frame of `Functional.lean`). -/
theorem Y_inner_u_al (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    Y1 θ t * sin (θ - t) + Y2 θ t * cos (θ - t) =
      1 + Acute.Fn.As θ t + tan (θ / 2) * sin (θ - t) := by
  have hsplit : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  have hsc := sin_sq_add_cos_sq θ
  rw [tan_half_eq hs]
  simp only [Y1, Y2, G, F, m, Acute.Fn.As, Acute.Fn.Z0]
  field_simp
  linear_combination (-(rexp (cos θ * (θ - t) / sin θ) - sin θ ^ 2 - cos θ ^ 2)) * hsplit +
    (sin (θ - t) - sin θ) * hsc

/-- **Proposition 8.4.1** in support data: `h_{K_θ}(β(t)) = y(t) · u_β(t) = b*(t) − τ sin t`. -/
theorem Y_inner_u_be (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (t : ℝ) :
    -(Y1 θ t * sin t) + Y2 θ t * cos t = 1 + Acute.Fn.Bs θ t - tan (θ / 2) * sin t := by
  have hsplit : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  have hsc := sin_sq_add_cos_sq θ
  rw [tan_half_eq hs]
  simp only [Y1, Y2, G, F, m, Acute.Fn.Bs, Acute.Fn.Z0]
  field_simp
  linear_combination (-(rexp (cos θ * t / sin θ) - sin θ ^ 2 - cos θ ^ 2)) * hsplit +
    (-(sin θ + sin t)) * hsc

end AngledSofa.OnePhase

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- A θ-cap (full turn) is cut out of the upper half-plane by its supporting half-planes with
normals `u_α(t)`, `u_β(t)`, `t ∈ [0, θ]` (Definition 5.3.1). -/
theorem IsCapθ.mem_iff_full (hK : IsCapθ θ θ K) {p : ℝ²} :
    p ∈ K ↔ 0 ≤ p 1 ∧ ∀ t ∈ Icc 0 θ,
      ⟪p, u (al θ t)⟫ ≤ suppA θ K t ∧ ⟪p, u (be t)⟫ ≤ suppB K t := by
  have h3 : ⟪p, u (3 * π / 2)⟫ = -p 1 := by
    rw [show 3 * π / 2 = be π by simp only [be]; ring, inner_u_be, sin_pi, cos_pi]; ring
  have hpi : ⟪p, u (al θ θ + π)⟫ = -p 1 := by
    rw [u_add_pi, inner_neg_right, inner_u_al, sub_self, sin_zero, cos_zero]; ring
  rw [hK.mem_iff]
  simp only [capN, capJ, mem_union, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    refine ⟨?_, fun t ht => ⟨h _ (Or.inl (Or.inl ⟨t, ht, rfl⟩)),
      h _ (Or.inl (Or.inr ⟨t, ht, rfl⟩))⟩⟩
    have := h _ (Or.inr (Or.inr rfl))
    rw [h3, hK.supp_floor] at this
    linarith
  · rintro ⟨h0, h⟩ φ hφ
    rcases hφ with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | rfl | rfl
    · exact (h t ht).1
    · exact (h t ht).2
    · rw [hpi, hK.supp_end_pi]; linarith
    · rw [h3, hK.supp_floor]; linarith

/-- **Theorem 8.4.5(b)** (equality in the one-phase bound), in sofa form: for `0 < θ ≤ φ*`, a
θ-cap `K` with `Q(K) = A₁(θ)` is a horizontal translate of `K_θ`, so that
`K ∖ N(K) = S_θ + (v, 0)`. (The hypotheses `N(K) ⊆ K` and (WI) of `OnePhaseRigid` are not
needed.) -/
theorem onePhaseRigid : OnePhaseRigid := by
  intro θ K h0 hφ hK _ _ hQ
  have h1 : θ < π / 2 := hφ.trans_lt φStar_lt_pi_div_two'
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).ne'
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [Qone_eq_Phi h0 h1 hK] at hQ
  have hsq := Fn.squares_ae_zero h0 h1 hLa hLb ha1 hb1 hQ
  set C := Fn.yD θ (suppB K) θ / sin θ
  have hy := Fn.yD_eq_of_mL h0 h1 hLb hb1 (hsq.mono fun t ht ht' => (ht ht').2)
  have hx := Fn.xD_eq_of_fL h0 h1 hLa ha1 C hy (hsq.mono fun t ht ht' => (ht ht').1)
  set v := -(C + tan (θ / 2)) with hv
  -- the support data of `K` are those of `K_θ + (v, 0)`
  have hav : ∀ t ∈ Icc 0 θ, ∀ p : ℝ²,
      OnePhase.aval θ t (p 0 - v) (p 1) = ⟪p, u (al θ t)⟫ - suppA θ K t := by
    intro t ht p
    have e := hx t ht
    have e2 := OnePhase.Y_inner_u_al hs hc t
    simp only [Fn.xD] at e
    rw [inner_u_al]
    simp only [OnePhase.aval]
    linarith
  have hbv : ∀ t ∈ Icc 0 θ, ∀ p : ℝ²,
      OnePhase.bval θ t (p 0 - v) (p 1) = ⟪p, u (be t)⟫ - suppB K t := by
    intro t ht p
    have e : suppB K t - 1 - Fn.Bs θ t = C * sin t := hy t ht
    have e2 := OnePhase.Y_inner_u_be hs hc t
    rw [inner_u_be]
    simp only [OnePhase.bval]
    linear_combination e - e2 + sin t * hv
  refine ⟨v, ?_⟩
  ext p
  rw [Set.image_add_right, mem_preimage, OnePhase.mem_onePhaseSofa_iff h0 hs hc]
  have e0 : (p + -!₂[v, 0]) 0 = p 0 - v := by simp; ring
  have e1 : (p + -!₂[v, 0]) 1 = p 1 := by simp
  rw [e0, e1, Set.mem_sdiff, hK.mem_iff_full]
  have hal : ∀ q : ℝ², ⟪q, u (al θ θ)⟫ = q 1 := fun q => by
    rw [inner_u_al, sub_self, sin_zero, cos_zero]; ring
  have hbe : ∀ q : ℝ², ⟪q, u (be 0)⟫ = q 1 := inner_u_be_zero
  simp only [nicheθ, fanθ, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop, wedgeS, hpLt,
    OnePhase.InCap, OnePhase.InWedge, hal]
  constructor
  · rintro ⟨⟨hp0, hK'⟩, hN⟩
    refine ⟨⟨hp0, ?_, fun t ht => ⟨?_, ?_⟩⟩, fun t ht hw => ?_⟩
    · have := (hK' θ ⟨h0.le, le_rfl⟩).1
      rw [hal, ha1] at this; exact this
    · rw [hav t ht]; linarith [(hK' t ht).1]
    · rw [hbv t ht]; linarith [(hK' t ht).2]
    · rw [hav t ht, hbv t ht] at hw
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        have := hw.2
        rw [hbe, hb1] at this; linarith
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · subst h'
        have := hw.1
        rw [hal, ha1] at this; linarith
      simp only [suppA, suppB] at hw
      exact hN ⟨⟨hp0, hp0⟩, t, ⟨h, h'⟩, by linarith [hw.1], by linarith [hw.2]⟩
  · rintro ⟨⟨hp0, -, hcap⟩, hw⟩
    refine ⟨⟨hp0, fun t ht => ⟨?_, ?_⟩⟩, ?_⟩
    · have := (hcap t ht).1; rw [hav t ht] at this; linarith
    · have := (hcap t ht).2; rw [hbv t ht] at this; linarith
    · rintro ⟨-, t, ht, hA, hB⟩
      refine hw t (Ioo_subset_Icc_self ht) ⟨?_, ?_⟩
      · rw [hav t (Ioo_subset_Icc_self ht)]; simp only [suppA]; linarith
      · rw [hbv t (Ioo_subset_Icc_self ht)]; simp only [suppB]; linarith

end AngledSofa.Acute
