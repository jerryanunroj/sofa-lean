import SofaProof.Obtuse.PatternI.C2071
import SofaProof.Acute.DensityConsequences

/-!
# Lemma 20.8.1: the corner height

For a regular cap and `0 ≤ t ≤ θ` (`π/2 < θ < π`), **Lemma 20.8.1** states
`q₂(t) = ∫₀ᵗ sin r (1 − ρ_β(r)) dr + sG(t) sin t = ∫ₜ^θ sin(θ − r)(1 − ρ_α(r)) dr + sF(t) sin(θ − t)`
and `q₂' = G sin(θ − t) − F sin t`.

## Main results

* `C2087L.edgeLength_al_eq_zero`, `C2087L.edgeLength_be_eq_zero`: a regular cap has no atoms at
  `α(t)` for `t ∈ [0, θ)` or at `β(t)` for `t ∈ (0, θ]`.
* `C2087L.cornerH_zero`, `C2087L.cornerH_right`: `q₂(0) = q₂(θ) = 0` for every cap.
* `C2087L.hasDerivWithinAt_cornerH`: `q₂' = G sin(θ − t) − F sin t` on `[0, θ]`, for a regular
  cap. This is the derivative statement of Lemma 20.8.1, and needs only regularity.
* `C2087L.cornerH_eq_integral`: `q₂(t) = ∫₀ᵗ (G sin(θ − r) − F sin r) dr`, when `F`, `G` are
  continuous on `[0, θ]`.
* `C2087L.lem2081_G`, `C2087L.lem2081_F`: the two integral formulas of Lemma 20.8.1, from the
  kinematics (19.5) in integral form, which are taken as hypotheses.

## Proof

The identity `q₂ s = (a − 1) sin t + (b − 1) sin(θ − t)` (Lemma 2.4.2) is differentiated with
`a' = e⁻_K ∘ α` and `b' = e⁺_K ∘ β` (no atoms), which gives `q₂'`. Then
`q₂(t) = ∫₀ᵗ q₂'` by the fundamental theorem of calculus. The integral formulas follow by
integrating `(sG sin)' = sG' sin + sG cos` by parts, with `G` absolutely continuous by (19.5).
The paper takes heights in `q = c_β − u_β − sGv_β` instead; the two computations are
equivalent.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace C2087L

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Coordinates -/

theorem inner_v_al_coord (θ t : ℝ) (w : ℝ²) :
    ⟪w, v (al θ t)⟫ = -(w 0 * cos (θ - t)) + w 1 * sin (θ - t) := by
  rw [inner_eq, v_coord_zero, v_coord_one, show al θ t = π / 2 - (θ - t) by simp only [al]; ring,
    sin_pi_div_two_sub, cos_pi_div_two_sub]
  ring

theorem inner_v_be_coord (t : ℝ) (w : ℝ²) :
    ⟪w, v (be t)⟫ = -(w 0 * cos t) - w 1 * sin t := by
  rw [inner_eq, v_coord_zero, v_coord_one, be, sin_add_pi_div_two, cos_add_pi_div_two]
  ring

theorem sin_pos_of_lt_pi' (hθπ : θ < π) : 0 < θ → 0 < sin θ := fun h =>
  sin_pos_of_pos_of_lt_pi h hθπ

theorem one_add_cos_ne (hθπ : θ < π) (hθ0 : 0 ≤ θ) : 1 + cos θ ≠ 0 := by
  have : -1 < cos θ := by
    rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi hθ0 le_rfl hθπ
  linarith

/-! ## No atoms -/

theorem edgeLength_al_eq_zero (hθ : 0 < θ) (hK : IsRegularCapI θ K) {t : ℝ}
    (ht : t ∈ Ico 0 θ) : edgeLength K (al θ t) = 0 := by
  have hmem : al θ t ∈ Jθ θ \ {π / 2} :=
    ⟨⟨by simp only [al]; linarith [ht.1], by simp only [al]; linarith [ht.2]⟩, by
      simp only [al, mem_singleton_iff]; intro h; linarith [ht.2]⟩
  have h0 : (sigmaK K).restrict (Jθ θ \ {π / 2}) {al θ t} = 0 := hK.ac Real.volume_singleton
  rw [Measure.restrict_apply (measurableSet_singleton _), singleton_inter_of_mem hmem,
    sigmaK_singleton hK.isCap.isCompact hK.isCap.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
    (edgeLength_nonneg hK.isCap.isCompact hK.isCap.nonempty _)

theorem edgeLength_be_eq_zero (hθ : 0 < θ) (hK : IsRegularCapI θ K) {t : ℝ}
    (ht : t ∈ Ioc 0 θ) : edgeLength K (be t) = 0 := by
  have hmem : be t ∈ Jθ θ \ {π / 2} :=
    ⟨⟨by simp only [be]; linarith [ht.1], by simp only [be]; linarith [ht.2]⟩, by
      simp only [be, mem_singleton_iff]; intro h; linarith [ht.1]⟩
  have h0 : (sigmaK K).restrict (Jθ θ \ {π / 2}) {be t} = 0 := hK.ac Real.volume_singleton
  rw [Measure.restrict_apply (measurableSet_singleton _), singleton_inter_of_mem hmem,
    sigmaK_singleton hK.isCap.isCompact hK.isCap.nonempty] at h0
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h0)
    (edgeLength_nonneg hK.isCap.isCompact hK.isCap.nonempty _)

/-! ## End values -/

/-- `q₂(0) = 0`: the corner starts on the floor. -/
theorem cornerH_zero (hθ : 0 < θ) (hθπ : θ < π) (hK : IsCapI θ K) : cornerH θ K 0 = 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ hθπ
  have e := C2071.cornerH_mul_sin hs.ne' (one_add_cos_ne hθπ hθ.le) K 0
  have hb : be 0 = π / 2 := by simp [be]
  rw [hb, hK.supp_top, sin_zero] at e
  have : cornerH θ K 0 * sin θ = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h hs.ne'

/-- `q₂(θ) = 0`: the corner ends on the floor. -/
theorem cornerH_right (hθ : 0 < θ) (hθπ : θ < π) (hK : IsCapI θ K) : cornerH θ K θ = 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hθ hθπ
  have e := C2071.cornerH_mul_sin hs.ne' (one_add_cos_ne hθπ hθ.le) K θ
  have ha : al θ θ = π / 2 := by simp [al]
  rw [ha, hK.supp_top] at e
  simp only [sub_self, sin_zero, zero_mul, mul_zero, add_zero] at e
  rcases mul_eq_zero.1 e with h | h
  · exact h
  · exact absurd h hs.ne'

/-! ## The derivative -/

/-- **Lemma 20.8.1** (derivative): `q₂' = G sin(θ − t) − F sin t` on `[0, θ]`, for a regular
cap. -/
theorem hasDerivWithinAt_cornerH (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {t : ℝ} (ht : t ∈ Icc 0 θ) :
    HasDerivWithinAt (cornerH θ K) (armG θ K t * sin (θ - t) - armF θ K t * sin t)
      (Icc 0 θ) t := by
  have hs := sin_pos_of_pos_of_lt_pi hθ hθπ
  have hc := one_add_cos_ne hθπ hθ.le
  have hfun : cornerH θ K = fun x =>
      ((supportFn K (al θ x) - 1) * sin x + (supportFn K (be x) - 1) * sin (θ - x)) /
        sin θ := by
    funext x
    rw [eq_div_iff hs.ne', C2071.cornerH_mul_sin hs.ne' hc]
  have hA := hasDerivWithinAt_suppA (ω := θ) hK.isCap.isCompact hK.isCap.nonempty
    (fun x hx => edgeLength_al_eq_zero hθ hK hx) ht
  have hB := hasDerivWithinAt_suppB (ω := θ) hK.isCap.isCompact hK.isCap.nonempty
    (fun x hx => edgeLength_be_eq_zero hθ hK hx) ht
  have hsin : HasDerivWithinAt sin (cos t) (Icc 0 θ) t := (hasDerivAt_sin t).hasDerivWithinAt
  have hsinT : HasDerivWithinAt (fun x => sin (θ - x)) (cos (θ - t) * -1) (Icc 0 θ) t :=
    ((hasDerivAt_sin (θ - t)).comp t ((hasDerivAt_id' t).const_sub θ)).hasDerivWithinAt
  have hall := (((hA.sub_const 1).mul hsin).add ((hB.sub_const 1).mul hsinT)).div_const (sin θ)
  rw [hfun]
  refine hall.congr_deriv ?_
  have hqA := inner_innerC_u_al hs.ne' hc K t
  have hqB := inner_innerC_u_be hs.ne' hc K t
  rw [C2071.inner_u_al_coord] at hqA
  rw [C2071.inner_u_be_coord] at hqB
  unfold armF armG
  rw [inner_v_al_coord, inner_v_be_coord, ← hqA, ← hqB]
  field_simp
  ring

/-- `q₂` is continuous on `[0, θ]`, for a regular cap. -/
theorem continuousOn_cornerH (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    ContinuousOn (cornerH θ K) (Icc 0 θ) := fun _ hx =>
  (hasDerivWithinAt_cornerH hθ hθπ hK hx).continuousWithinAt

/-- `q₂(t) = ∫₀ᵗ (G sin(θ − r) − F sin r) dr`, for a regular cap with continuous arms. -/
theorem cornerH_eq_integral (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (hFc : ContinuousOn (armF θ K) (Icc 0 θ)) (hGc : ContinuousOn (armG θ K) (Icc 0 θ))
    {t : ℝ} (ht : t ∈ Icc 0 θ) :
    cornerH θ K t = ∫ r in (0 : ℝ)..t, (armG θ K r * sin (θ - r) - armF θ K r * sin r) := by
  have hsub : Icc 0 t ⊆ Icc 0 θ := Icc_subset_Icc_right ht.2
  have hdc : ContinuousOn (fun r => armG θ K r * sin (θ - r) - armF θ K r * sin r)
      (Icc 0 t) :=
    ((hGc.mono hsub).mul (continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn).sub
      ((hFc.mono hsub).mul continuous_sin.continuousOn)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
      ((continuousOn_cornerH hθ hθπ hK).mono hsub) ?_
      (hdc.intervalIntegrable_of_Icc ht.1), cornerH_zero hθ hθπ hK.isCap, sub_zero]
  intro x hx
  have hx' : x ∈ Ioo 0 θ := ⟨hx.1, hx.2.trans_le ht.2⟩
  exact ((hasDerivWithinAt_cornerH hθ hθπ hK (Ioo_subset_Icc_self hx')).hasDerivAt
    (Icc_mem_nhds hx'.1 hx'.2)).hasDerivWithinAt

/-! ## The integral formulas -/

/-- Integration by parts against an absolutely continuous primitive: if `P = P₀ + ∫₀ˣ g` on
`[a, b]` and `w` is `C¹`, then `∫ₐᵇ (g w + P w') = P(b) w(b) − P(a) w(a)`. -/
theorem integral_parts {P g w w' : ℝ → ℝ} {a b P₀ : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hP : ∀ x ∈ Icc a b, P x = P₀ + ∫ y in a..x, g y)
    (hw : ContDiff ℝ 1 w) (hw' : ∀ x, HasDerivAt w (w' x) x) :
    ∫ x in a..b, (g x * w x + P x * w' x) = P b * w b - P a * w a := by
  set Pt : ℝ → ℝ := fun x => P₀ + ∫ y in a..x, g y with hPt
  have hac : AbsolutelyContinuousOnInterval Pt a b := by
    have h1 := hg.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
    have h2 : AbsolutelyContinuousOnInterval (fun _ : ℝ => P₀) a b :=
      (contDiff_const (c := P₀)).contDiffOn.absolutelyContinuousOnInterval
    exact h2.add h1
  have hwac : AbsolutelyContinuousOnInterval w a b := hw.contDiffOn.absolutelyContinuousOnInterval
  have key := hac.integral_deriv_mul_eq_sub hwac
  have hPa : Pt a = P a := by rw [hP a ⟨le_rfl, hab⟩]
  have hPb : Pt b = P b := by rw [hP b ⟨hab, le_rfl⟩]
  rw [hPa, hPb] at key
  rw [← key]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxI
  have hxI' : x ∈ uIcc a b := uIoc_subset_uIcc hxI
  have hxab : x ∈ Icc a b := by rwa [uIcc_of_le hab] at hxI'
  have hd : HasDerivAt Pt (g x) x :=
    (hx hxI' a (by simp [hab])).const_add P₀
  rw [hd.deriv, (hw' x).deriv, hP x hxab]

/-- **Lemma 20.8.1**, first formula: `q₂(t) = ∫₀ᵗ sin r (1 − ρ_β(r)) dr + sG(t) sin t`, from the
kinematics `sG' = −1 − F + |c|G + ρ_β` of (19.5) in integral form. -/
theorem lem2081_G (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (hFc : ContinuousOn (armF θ K) (Icc 0 θ)) (hGc : ContinuousOn (armG θ K) (Icc 0 θ))
    (hρ : IntervalIntegrable (rhoBe K) volume 0 θ)
    (hGk : ∀ t ∈ Icc 0 θ, armG θ K t = armG θ K 0 +
      ∫ x in (0 : ℝ)..t, (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ) :
    ∀ t ∈ Icc 0 θ, cornerH θ K t =
      (∫ r in (0 : ℝ)..t, sin r * (1 - rhoBe K r)) + sin θ * armG θ K t * sin t := by
  intro t ht
  have hs := sin_pos_of_pos_of_lt_pi hθ hθπ
  set F := armF θ K
  set G := armG θ K
  set ρ := rhoBe K
  have hsub : Icc 0 t ⊆ Icc 0 θ := Icc_subset_Icc_right ht.2
  have huI : uIcc 0 t = Icc 0 t := uIcc_of_le ht.1
  have hρt : IntervalIntegrable ρ volume 0 t :=
    hρ.mono_set (by rw [huI, uIcc_of_le hθ.le]; exact hsub)
  have hFi : IntervalIntegrable F volume 0 t := (hFc.mono hsub).intervalIntegrable_of_Icc ht.1
  have hGi : IntervalIntegrable G volume 0 t := (hGc.mono hsub).intervalIntegrable_of_Icc ht.1
  have hg : IntervalIntegrable (fun x => (-1 - F x - cos θ * G x + ρ x) / sin θ) volume 0 t :=
    ((((intervalIntegrable_const (c := (-1 : ℝ))).sub hFi).sub (hGi.const_mul (cos θ))).add
      hρt).div_const (sin θ)
  have hparts := integral_parts ht.1 hg (P := G) (P₀ := G 0)
    (fun x hx => hGk x (hsub hx)) contDiff_sin hasDerivAt_sin
  rw [sin_zero, mul_zero, sub_zero] at hparts
  have h1 : IntervalIntegrable (fun r => sin r * (1 - ρ r)) volume 0 t :=
    ((intervalIntegrable_const (c := (1 : ℝ))).sub hρt).continuousOn_mul
      continuous_sin.continuousOn
  have h2 : IntervalIntegrable (fun x => (-1 - F x - cos θ * G x + ρ x) / sin θ * sin x +
      G x * cos x) volume 0 t :=
    (hg.mul_continuousOn continuous_sin.continuousOn).add
      (hGi.mul_continuousOn continuous_cos.continuousOn)
  rw [cornerH_eq_integral hθ hθπ hK hFc hGc ht]
  calc ∫ r in (0 : ℝ)..t, (G r * sin (θ - r) - F r * sin r)
      = ∫ r in (0 : ℝ)..t, (sin r * (1 - ρ r) + sin θ *
          ((-1 - F r - cos θ * G r + ρ r) / sin θ * sin r + G r * cos r)) := by
        congr 1; funext r
        rw [sin_sub]
        field_simp
        ring
    _ = (∫ r in (0 : ℝ)..t, sin r * (1 - ρ r)) + sin θ * ∫ r in (0 : ℝ)..t,
          ((-1 - F r - cos θ * G r + ρ r) / sin θ * sin r + G r * cos r) := by
        rw [intervalIntegral.integral_add h1 (h2.const_mul (sin θ)),
          intervalIntegral.integral_const_mul]
    _ = _ := by rw [hparts]; ring

/-- **Lemma 20.8.1**, second formula:
`q₂(t) = ∫ₜ^θ sin(θ − r)(1 − ρ_α(r)) dr + sF(t) sin(θ − t)`, from the kinematics
`sF' = 1 + G − |c|F − ρ_α` of (19.5) in integral form. -/
theorem lem2081_F (hθ : 0 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    (hFc : ContinuousOn (armF θ K) (Icc 0 θ)) (hGc : ContinuousOn (armG θ K) (Icc 0 θ))
    (hρ : IntervalIntegrable (rhoAl θ K) volume 0 θ)
    (hFk : ∀ t ∈ Icc 0 θ, armF θ K t = armF θ K 0 +
      ∫ x in (0 : ℝ)..t, (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ) :
    ∀ t ∈ Icc 0 θ, cornerH θ K t =
      (∫ r in t..θ, sin (θ - r) * (1 - rhoAl θ K r)) + sin θ * armF θ K t * sin (θ - t) := by
  intro t ht
  have hs := sin_pos_of_pos_of_lt_pi hθ hθπ
  set F := armF θ K
  set G := armG θ K
  set ρ := rhoAl θ K
  have hsub : Icc t θ ⊆ Icc 0 θ := Icc_subset_Icc_left ht.1
  have huI : uIcc t θ = Icc t θ := uIcc_of_le ht.2
  have hρt : IntervalIntegrable ρ volume t θ :=
    hρ.mono_set (by rw [huI, uIcc_of_le hθ.le]; exact hsub)
  have hFi : IntervalIntegrable F volume t θ := (hFc.mono hsub).intervalIntegrable_of_Icc ht.2
  have hGi : IntervalIntegrable G volume t θ := (hGc.mono hsub).intervalIntegrable_of_Icc ht.2
  set f : ℝ → ℝ := fun x => (1 + G x + cos θ * F x - ρ x) / sin θ with hf
  have hg : IntervalIntegrable f volume t θ :=
    ((((intervalIntegrable_const (c := (1 : ℝ))).add hGi).add (hFi.const_mul (cos θ))).sub
      hρt).div_const (sin θ)
  -- the kinematics restarted at `t`
  have hf0 : IntervalIntegrable f volume 0 θ := by
    have hF0 : IntervalIntegrable F volume 0 θ := hFc.intervalIntegrable_of_Icc hθ.le
    have hG0 : IntervalIntegrable G volume 0 θ := hGc.intervalIntegrable_of_Icc hθ.le
    exact ((((intervalIntegrable_const (c := (1 : ℝ))).add hG0).add
      (hF0.const_mul (cos θ))).sub hρ).div_const (sin θ)
  have hsub' : ∀ a b, 0 ≤ a → a ≤ b → b ≤ θ → uIcc a b ⊆ uIcc 0 θ := fun a b h1 h2 h3 => by
    rw [uIcc_of_le h2, uIcc_of_le hθ.le]; exact Icc_subset_Icc h1 h3
  have hFk' : ∀ x ∈ Icc t θ, F x = F t + ∫ y in t..x, f y := by
    intro x hx
    rw [hFk x (hsub hx), hFk t ht, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (hf0.mono_set (hsub' 0 t le_rfl ht.1 ht.2))
        (hf0.mono_set (hsub' t x ht.1 hx.1 hx.2))]
  have hw' : ∀ x, HasDerivAt (fun y => sin (θ - y)) (-cos (θ - x)) x := fun x =>
    ((hasDerivAt_sin (θ - x)).comp x ((hasDerivAt_id' x).const_sub θ)).congr_deriv (by ring)
  have hparts := integral_parts (w := fun y => sin (θ - y)) ht.2 hg hFk'
    (contDiff_sin.comp (contDiff_const.sub contDiff_id)) hw'
  simp only [sub_self, sin_zero, mul_zero, zero_sub] at hparts
  have h1 : IntervalIntegrable (fun r => sin (θ - r) * (1 - ρ r)) volume t θ :=
    ((intervalIntegrable_const (c := (1 : ℝ))).sub hρt).continuousOn_mul
      (continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
  have h2 : IntervalIntegrable (fun x => f x * sin (θ - x) + F x * -cos (θ - x))
      volume t θ :=
    (hg.mul_continuousOn (continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn).add
      (hFi.mul_continuousOn (continuous_cos.comp (continuous_const.sub continuous_id)).neg.continuousOn)
  have hq : cornerH θ K t = -∫ r in t..θ, (G r * sin (θ - r) - F r * sin r) := by
    have e1 := cornerH_eq_integral hθ hθπ hK hFc hGc ht
    have e2 := cornerH_eq_integral hθ hθπ hK hFc hGc ⟨hθ.le, le_rfl⟩
    rw [cornerH_right hθ hθπ hK.isCap] at e2
    have hdi : IntervalIntegrable (fun r => G r * sin (θ - r) - F r * sin r) volume 0 θ :=
      ((hGc.mul (continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn).sub
        (hFc.mul continuous_sin.continuousOn)).intervalIntegrable_of_Icc hθ.le
    have := intervalIntegral.integral_add_adjacent_intervals
      (hdi.mono_set (hsub' 0 t le_rfl ht.1 ht.2)) (hdi.mono_set (hsub' t θ ht.1 ht.2 le_rfl))
    linarith
  rw [hq]
  have hsplit : ∀ r, -(G r * sin (θ - r) - F r * sin r) =
      sin (θ - r) * (1 - ρ r) - sin θ * (f r * sin (θ - r) + F r * -cos (θ - r)) := by
    intro r
    rw [hf]
    have : sin r = sin θ * cos (θ - r) - cos θ * sin (θ - r) := by
      rw [show r = θ - (θ - r) by ring, sin_sub]; ring_nf
    rw [this]
    field_simp
    ring
  rw [← intervalIntegral.integral_neg]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub h1 (h2.const_mul (sin θ)),
    intervalIntegral.integral_const_mul, hparts]
  ring

end C2087L

end AngledSofa.Obtuse.PatternI
