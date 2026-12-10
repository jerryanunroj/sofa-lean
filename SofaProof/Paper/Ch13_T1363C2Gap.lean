import SofaProof.Paper.Ch13_T1363C2Smooth

/-!
# Theorem 13.6.3(a), "fails to be `C²` at `θ₁`": the obtuse sine residual on the Gerver side

Section 16.4.3, "Regularity at the switch": "The first difference between the two continuations
appears in the sine moment. Evaluate the analytic obtuse sine residual at a nearby Gerver
solution with the same `(λ, φ, L)`. Its propagated `Y` differs on `d < x < L` by
`∫_d^x e^{k(x-t)} (1 - X(t))/(2s) dt`. Integrating against `sin x` and using the vanishing Gerver
residual gives `I_O = (1 - w) sin M/(4s) (L - d)² + o((L - d)²)`."

In the coordinates `p = (θ, φ, ψ, λ)` of the two systems `PhiG`, `PhiO`:
* if the Gerver junction holds (`JG p = 0`), the obtuse arm `g_II` *is* the reflected Gerver arm
  `f_IV(θ - ·)` (`gII_eq_fIV`: both solve `g' = -k g + 1/2 - (τ + f_mid)/(2s)` with the same
  value at `φ`);
* on the middle piece `[ψ, θ - ψ]` the two arms differ by `E = g_II - f_mid(θ - ·)`, which solves
  `E' = -k E + F` with `E(ψ) = 0` and `F = 1/2 + (τ - f_mid)/(2s)` (`hasDerivAt_gapE`,
  `gapE_self`);
* hence (`MIO_sub_MIG`) `I_O - I_G = ∫_ψ^{θ-ψ} (E/s) sin(t - φ) dt` exactly, and
  (`gap_lower`) if `F ≥ m > 0` and `sin(t - φ) ≥ b > 0` on the middle piece, then
  `I_O - I_G ≥ (m b / 2) (θ - 2ψ)²`. Here `θ - 2ψ` is the paper's `L - d` (the length of the
  middle piece) and `F = (1 - w)/2` at the switch.
-/

noncomputable section

namespace AngledSofa.Paper.T1363C2

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive

local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- The difference `E = g_II - f_mid(θ - ·)` of the obtuse arm and the reflected Gerver arm on the
middle piece. -/
def gapE (p : P) (t : ℝ) : ℝ := gII p.1 p.2.1 p.2.2.2 t - fMid p.1 p.2.1 p.2.2.2 (p.1 - t)

/-- The forcing `F = 1/2 + (τ - f_mid)/(2s)` of `E` (the paper's `(1 - X)/2`, up to the
normalization of `X`). -/
def gapF (p : P) (x : ℝ) : ℝ :=
  1 / 2 + tan (p.1 / 2) / (2 * sin p.1) - fMid p.1 p.2.1 p.2.2.2 x / (2 * sin p.1)

/-- A function with nonnegative derivative on `(a, b)` is monotone on `[a, b]`. -/
theorem monotoneOn_of_hasDerivAt' {f f' : ℝ → ℝ} {a b : ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x).deriv]; exact h x hx)

/-- **Under the Gerver junction the obtuse arm is the reflected Gerver arm**: if
`f_IV(θ - φ) = g_I(φ)`, then `g_II(t) = f_IV(θ - t)` for every `t`. -/
theorem gII_eq_fIV {p : P} (hJ : JG p = 0) (t : ℝ) :
    gII p.1 p.2.1 p.2.2.2 t = fIV p.1 p.2.1 p.2.2.1 p.2.2.2 (p.1 - t) := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  simp only at hJ ⊢
  set D : ℝ → ℝ := fun t =>
    exp (cos θ / sin θ * (t - φ)) * (gII θ φ lam t - fIV θ φ ψ lam (θ - t)) with hDdef
  have hD : ∀ t, HasDerivAt D 0 t := by
    intro t
    have h1 := hasDerivAt_gII θ φ lam t
    have h2 := (hasDerivAt_fIV θ φ ψ lam (θ - t)).comp t ((hasDerivAt_id t).const_sub θ)
    have h3 : HasDerivAt (fun t => exp (cos θ / sin θ * (t - φ)))
        (exp (cos θ / sin θ * (t - φ)) * (cos θ / sin θ)) t := by
      have := (((hasDerivAt_id t).sub_const φ).const_mul (cos θ / sin θ)).exp
      simpa using this
    have := h3.mul (h1.sub h2)
    refine this.congr_deriv ?_
    simp only [Function.comp_apply, Pi.sub_apply, sub_sub_cancel]
    ring
  have hconst : D t = D φ :=
    is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv) t φ
  have hφ : D φ = 0 := by
    simp only [hDdef, sub_self, mul_zero, exp_zero, one_mul]
    have e : gII θ φ lam φ = gI θ lam φ := linODE_self _ _ _ _
    rw [e]
    unfold JG at hJ
    simp only at hJ
    linarith
  rw [hφ] at hconst
  have := (mul_eq_zero.mp hconst).resolve_left (exp_pos _).ne'
  linarith

theorem continuous_gapE (p : P) : Continuous (gapE p) := by
  unfold gapE
  have h1 := continuous_gII p.1 p.2.1 p.2.2.2
  have h2 := continuous_fMid p.1 p.2.1 p.2.2.2
  fun_prop

/-- **`E' = -k E + F`.** -/
theorem hasDerivAt_gapE (p : P) (hs : sin p.1 ≠ 0) (t : ℝ) :
    HasDerivAt (gapE p) (-(cos p.1 / sin p.1) * gapE p t + gapF p t) t := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  simp only at hs ⊢
  have h1 := hasDerivAt_gII θ φ lam t
  have h2 := (hasDerivAt_fMid θ φ lam (θ - t)).comp t ((hasDerivAt_id t).const_sub θ)
  refine (h1.sub h2).congr_deriv ?_
  simp only [gapE, gapF]
  field_simp
  ring

/-- **`E(ψ) = 0`** under the Gerver junction. -/
theorem gapE_self {p : P} (hJ : JG p = 0) : gapE p p.2.2.1 = 0 := by
  unfold gapE
  rw [gII_eq_fIV hJ, fIV_self]
  ring

/-- **The exact gap of the sine moments** (Section 16.4.3): under the Gerver junction,
`I_O - I_G = ∫_ψ^{θ-ψ} (E/s) sin(t - φ) dt`. -/
theorem MIO_sub_MIG {p : P} (hJ : JG p = 0) :
    momentIO p.1 p.2.1 p.2.2.1 p.2.2.2 - MIG p =
      ∫ t in p.2.2.1..p.1 - p.2.2.1, gapE p t / sin p.1 * sin (t - p.2.1) := by
  obtain ⟨θ, φ, ψ, lam⟩ := p
  simp only at hJ ⊢
  have hg := continuous_gII θ φ lam
  have hm := continuous_fMid θ φ lam
  have hcII : Continuous fun t =>
      ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * sin (t - φ) := by fun_prop
  have hcM : Continuous fun t => yM (θ, φ, ψ, lam) t * sin (t - φ) := by
    unfold yM; fun_prop
  unfold momentIO MIG
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ψ) (hcII.intervalIntegrable _ _)
    (hcII.intervalIntegrable _ _)]
  have e1 : (∫ t in φ..ψ, ((gII θ φ lam t - tan (θ / 2)) / sin θ - 1) * sin (t - φ)) =
      ∫ t in φ..ψ, yIV (θ, φ, ψ, lam) t * sin (t - φ) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [yIV]
    rw [gII_eq_fIV (p := (θ, φ, ψ, lam)) hJ]
  rw [e1, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hcII.intervalIntegrable _ _)
    (hcM.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [yM, gapE]
  ring

/-- **The lower bound** `I_O - I_G ≥ (m b / 2) (θ - 2ψ)²` on the Gerver side of the interface
(`ψ ≤ θ/2`), for `π/2 < θ < π`, under the Gerver junction, if `F ≥ m > 0` and
`sin(t - φ) ≥ b > 0` on the middle piece `[ψ, θ - ψ]`. -/
theorem gap_lower {p : P} (hθ0 : π / 2 < p.1) (hθπ : p.1 < π) (hJ : JG p = 0)
    (hψ : p.2.2.1 ≤ p.1 - p.2.2.1) {m b : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hF : ∀ x ∈ Icc p.2.2.1 (p.1 - p.2.2.1), m ≤ gapF p x)
    (hsin : ∀ x ∈ Icc p.2.2.1 (p.1 - p.2.2.1), b ≤ sin (x - p.2.1)) :
    m * b / 2 * (p.1 - 2 * p.2.2.1) ^ 2 ≤ momentIO p.1 p.2.1 p.2.2.1 p.2.2.2 - MIG p := by
  rw [MIO_sub_MIG hJ]
  set θ := p.1
  set ψ := p.2.2.1
  set φ := p.2.1
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hs1 : sin θ ≤ 1 := sin_le_one θ
  have hk : cos θ / sin θ < 0 := div_neg_of_neg_of_pos (cos_neg_of_pi_div_two_lt_of_lt hθ0
    (by linarith [pi_pos])) hs
  have hE := hasDerivAt_gapE p hs.ne'
  have hE0 : gapE p ψ = 0 := gapE_self hJ
  -- `E ≥ 0`
  have hpos : ∀ t ∈ Icc ψ (θ - ψ), 0 ≤ gapE p t := by
    have hd : ∀ t, HasDerivAt (fun t => exp (cos θ / sin θ * (t - ψ)) * gapE p t)
        (exp (cos θ / sin θ * (t - ψ)) * gapF p t) t := by
      intro t
      have h3 : HasDerivAt (fun t => exp (cos θ / sin θ * (t - ψ)))
          (exp (cos θ / sin θ * (t - ψ)) * (cos θ / sin θ)) t := by
        have := (((hasDerivAt_id t).sub_const ψ).const_mul (cos θ / sin θ)).exp
        simpa using this
      refine (h3.mul (hE t)).congr_deriv ?_
      ring
    have hmono := monotoneOn_of_hasDerivAt' hd fun x hx =>
      (mul_pos (exp_pos _) (hm.trans_le (hF x ⟨hx.1.le, hx.2.le⟩))).le
    intro t ht
    have := hmono ⟨le_rfl, hψ⟩ ht ht.1
    simp only [sub_self, mul_zero, exp_zero, hE0] at this
    exact nonneg_of_mul_nonneg_right (by linarith) (exp_pos _)
  -- `E ≥ m (t - ψ)`
  have hlin : ∀ t ∈ Icc ψ (θ - ψ), m * (t - ψ) ≤ gapE p t := by
    have hd : ∀ t, HasDerivAt (fun t => gapE p t - m * (t - ψ))
        (-(cos θ / sin θ) * gapE p t + gapF p t - m) t := by
      intro t
      exact ((hE t).sub (((hasDerivAt_id t).sub_const ψ).const_mul m)).congr_deriv (by ring)
    have hmono := monotoneOn_of_hasDerivAt' hd fun x hx => by
      have h1 := hpos x ⟨hx.1.le, hx.2.le⟩
      have h2 := hF x ⟨hx.1.le, hx.2.le⟩
      nlinarith
    intro t ht
    have := hmono ⟨le_rfl, hψ⟩ ht ht.1
    simp only [sub_self, mul_zero, hE0] at this
    linarith
  -- the integral
  have hcE := continuous_gapE p
  have hint : ∫ t in ψ..θ - ψ, m * b * (t - ψ) = m * b / 2 * (θ - 2 * ψ) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => m * b / 2 * (t - ψ) ^ 2) (fun t _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · ring
    · have := (((hasDerivAt_id t).sub_const ψ).pow 2).const_mul (m * b / 2)
      refine this.congr_deriv ?_
      simp
      ring
  rw [← hint]
  refine intervalIntegral.integral_mono_on hψ (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have h1 := hlin t ht
  have h2 := hpos t ht
  have h3 := hsin t ht
  have hEs : gapE p t ≤ gapE p t / sin θ := by
    rw [le_div_iff₀ hs]; nlinarith
  have h4 : 0 ≤ m * (t - ψ) := mul_nonneg hm.le (by linarith [ht.1])
  calc m * b * (t - ψ) = (m * (t - ψ)) * b := by ring
    _ ≤ (gapE p t / sin θ) * sin (t - φ) :=
        mul_le_mul (h1.trans hEs) h3 hb.le (h2.trans hEs)

/-! ## Continuity of the forcing -/

/-- The forcing `F` is continuous in `(p, x)` on the strip. -/
theorem continuousOn_gapF :
    ContinuousOn (fun w : P × ℝ => gapF w.1 w.2) (SP ×ˢ univ) := by
  have h1 := cdn_lift (n := 0) (Z := P) (S := SP) (cdnP1 (T := SP))
  have hne : ∀ w ∈ SP ×ˢ (univ : Set ℝ), 2 * sin w.1.1 ≠ 0 := fun w hw =>
    mul_ne_zero two_ne_zero (sin_pos_W (SPx_W w hw)).ne'
  have h : ContDiffOn ℝ (0 : ℕ) (fun w : P × ℝ => gapF w.1 w.2) (SP ×ˢ univ) := by
    unfold gapF
    exact (contDiffOn_const.add ((cdn_tan_half h1 SPx_W).div
      (contDiffOn_const.mul (cdn_sin h1)) hne)).sub
      ((cdn_fMid isOpen_SPx h1 SPx_W (cdn_lift cdnP2) (cdn_lift cdnP4) contDiffOn_snd).div
        (contDiffOn_const.mul (cdn_sin h1)) hne)
  exact h.continuousOn

end AngledSofa.Paper.T1363C2
