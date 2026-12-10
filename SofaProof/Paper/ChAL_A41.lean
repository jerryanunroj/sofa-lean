import SofaProof.Paper.Ch10Thm1051Bounds

/-!
# Lemma A.4.1: correction to the one-phase arm

In Appendix A the middle arm of the five-phase solution is written as
`F_m(t) = F₁(t) + κ e^{kt}/s`, `k = cot θ`, with the one-phase arm
`F₁(t) = c/s² + t ex(kt)/s³` and `t ex(kt) = ∫_0^t e^{kx} dx` (Section A.1.1). Here
`F = (f − τ)/s`. In terms of the constants `(φ, ψ, λ)` of a root, `s F(φ) = f_I(φ) − τ`, so
`κ = e^{−kφ} (f_I(φ) − τ − s F₁(φ))` (`kappaA41`). On phase IV,
`F(x) = F_m(x) + δ(x − θ + ψ)/s`, so `δ(ℓ) = s F(χ) − s F_m(χ)` with `ℓ = ψ − φ`,
`χ = θ − φ` (`deltaA`). `P₀` is the residual of (P) on the one-phase profile
`f₁ = τ + s F₁` (`P0A`) and `D_t = E(t) − E(θ − t)`, `E(t) = e^{kt} sin(θ − t)`, is the
primitive (A.4) (`DA`).

## Main results

* `lemmaA41 : LemmaA41`: **Lemma A.4.1**. For `φ* < θ ≤ π/2` and every root `(φ, ψ, λ)`
  (`GerverTypeRoot`), `0 ≤ s(1 + c)κ < 1/7`.

The proof follows the printed one. Its inputs are proved here at every root:

* `kappaA41_nonneg`: `κ ≥ 0` (Section A.3). We have `κ(0, ψ) = 0`, and at fixed `ψ` the
  derivative of `κ` in `φ` is `e^{−kφ}` times a nonnegative quotient (the paper's
  `κ_φ = m/P_κ`), on the whole segment `0 ≤ φ`, `φ + ψ ≤ θ/2`.
* `deltaA_nonpos`: `δ(ℓ) ≤ 0` (Step 5 of Section A.2). Since `F(ψ) < 1`, `G < 1` on phase IV,
  and `δ′ = kδ + (G − 1)/2` with `δ(0) = 0`.
* `correctedEq`: the corrected equation `0 = P₀(φ) + κ D_φ − δ(ℓ) sin φ`, from (P) and (A.4).
* `lemmaA12`: the parts of **Lemma A.1.2** that are used: `c < c◦ = (√3 − 1)/2`,
  `s² F₁(θ) = 2 + s N₁(θ) ≤ 2` and `e^{kθ} ≤ 1 + 2c − c²`.
* `G1_le_half`: the first arm bound of (A.9), `F₁(t) ≤ 1/2` on `[0, φ]`, from (A.7).
* `hasDerivAt_P0A`, `neg_deriv_P0A_le`, `neg_P0A_le`: the identity
  `−P₀′(t) = (F₁(t) − ½) sin t + F₁(θ − t) sin(θ − t)`, the bound
  `−P₀′(t) ≤ s F₁(θ) ≤ 2/s` on `[0, φ]`, and `−P₀(φ) ≤ 2φ/s`.
* `hasDerivAt_DA`, `neg_deriv_DA_le`, `DA_ge`: `−D_t′ ≤ e^{kt} + e^{k(θ−t)} ≤ 2(1 + c)`, and
  `D_φ ≥ s(1 − 2p)` with `p = sφ/(1 − c) = (1 + c)φ/s`.
* `lemmaA41_estimate`: the closing estimate (A.10) on these inputs, with `p < 1/16` from
  Theorem 10.5.1.

The bounds of Theorem 10.5.1 (`sφ ≤ (1 − c)³/12` and `sφ < (1 − c)/16`) hold at every root,
because the root is unique (`root_facts`).

The bound on `−P₀′` needs only the first arm bound of (A.9), `s²(1 − 2F₁(t)) ≥ 0` on
`[0, φ]`. We prove it directly in the form `E_k(t)/s ≤ j(c)/2`, from `E_k(t) ≤ t e^{kθ}`,
Lemma A.1.2 and (A.7), instead of passing through (A.8). The second bound of (A.9),
`j(cos(θ − t)) > 0`, is not used in the proof of Lemma A.4.1.
-/

noncomputable section

namespace AngledSofa.Paper.LA41

open Real Set FivePhase

/-- The one-phase arm `F₁(t) = c/s² + (∫_0^t e^{kx} dx)/s³` of Section A.1.1. -/
def F1A (θ t : ℝ) : ℝ :=
  cos θ / sin θ ^ 2 + (∫ x in (0 : ℝ)..t, exp (cos θ / sin θ * x)) / sin θ ^ 3

/-- A function with a derivative at every point of `[a, b]` that is nonnegative inside is
monotone on `[a, b]`. -/
theorem monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(hf x (Ioo_subset_Icc_self hx)).deriv]
    exact h x hx

/-- `F₀(t) = E_k(t) = ∫_0^t e^{kx} dx`. -/
theorem F0_zero_eq_integral (θ t : ℝ) :
    F0 θ 0 t = ∫ x in (0 : ℝ)..t, exp (cos θ / sin θ * x) := by
  rw [F0, linODE_def, mul_zero, zero_add]
  have := intervalIntegral.integral_comp_sub_left
    (fun x => exp (cos θ / sin θ * x)) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at this
  rw [← this]
  simp

/-- `s F₁ = G₁`: the paper's one-phase arm is the repository's `F1`. -/
theorem F1A_eq {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) : F1A θ t = F1 θ t := by
  have hk := mul_F0 θ 0 t
  rw [F1A, F1, G1, ← F0_zero_eq_integral]
  have hexp : exp (cos θ / sin θ * (t - 0)) = 1 + cos θ / sin θ * F0 θ 0 t := by linarith
  rw [hexp]
  field_simp
  linear_combination (-F0 θ 0 t) * sin_sq_add_cos_sq θ

/-- `s G₁(t) = c + E_k(t)/s` with `E_k(t) = F₀(t)`. -/
theorem sin_mul_G1 {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    sin θ * G1 θ t = cos θ + F0 θ 0 t / sin θ := by
  have hk := mul_F0 θ 0 t
  rw [G1]
  have hexp : exp (cos θ / sin θ * (t - 0)) = 1 + cos θ / sin θ * F0 θ 0 t := by linarith
  rw [hexp]
  field_simp
  linear_combination (F0 θ 0 t) * sin_sq_add_cos_sq θ

/-- Restarting the one-phase arm at `φ`. -/
theorem G1_restart (θ φ x : ℝ) :
    G1 θ x = exp (cos θ / sin θ * (x - φ)) * G1 θ φ + F0 θ φ x := by
  rw [G1, G1, F0_split θ 0 φ x]
  have : exp (cos θ / sin θ * (x - 0)) =
      exp (cos θ / sin θ * (x - φ)) * exp (cos θ / sin θ * (φ - 0)) := by
    rw [← exp_add]; ring_nf
  rw [this]; ring

/-- The middle arm is the one-phase arm plus the free exponential. -/
theorem midArm_eq (θ φ d x : ℝ) :
    midArm θ φ d x = G1 θ x + exp (cos θ / sin θ * (x - φ)) * (d - G1 θ φ) := by
  rw [midArm, G1_restart θ φ x]; ring

/-- `e^{−kφ} e^{kx} = e^{k(x − φ)}`. -/
theorem exp_restart (k φ x : ℝ) : exp (-(k * φ)) * exp (k * x) = exp (k * (x - φ)) := by
  rw [← exp_add]; ring_nf

/-- `F₀(t) ≤ t e^{kt}` for `t ≥ 0`, `k ≥ 0`. -/
theorem F0_le {θ t : ℝ} (hk : 0 ≤ cos θ / sin θ) (ht : 0 ≤ t) :
    F0 θ 0 t ≤ t * exp (cos θ / sin θ * t) := by
  rw [F0, linODE_def, mul_zero, zero_add]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    (f := fun x => exp (cos θ / sin θ * (t - x)) * 1)
    (g := fun _ => exp (cos θ / sin θ * t))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (continuous_const.intervalIntegrable _ _) fun x hx => by
      simp only [mul_one]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.1]) hk)
  simpa using h

/-- `G₁ ≥ 0` on `[0, ∞)`. -/
theorem G1_nonneg {θ y : ℝ} (hk : 0 ≤ cos θ / sin θ) (hy : 0 ≤ y) : 0 ≤ G1 θ y := by
  rw [G1]
  have := F0_nonneg (θ := θ) (φ := 0) (t := y) hy
  positivity

/-- `G₁` is monotone on `[0, ∞)`. -/
theorem G1_mono {θ a b : ℝ} (hk : 0 ≤ cos θ / sin θ) (ha : 0 ≤ a) (hab : a ≤ b) :
    G1 θ a ≤ G1 θ b := by
  have := monotoneOn_Icc_of_hasDerivAt (f := G1 θ) (a := 0) (b := b)
    (fun x _ => hasDerivAt_G1 θ x) fun x hx => by
      have := mul_nonneg hk (G1_nonneg hk hx.1.le); linarith
  exact this ⟨ha, hab⟩ ⟨ha.trans hab, le_rfl⟩ hab

/-- The middle arm is monotone on `[φ, ∞)` when `d ≥ 0`. -/
theorem midArm_mono {θ φ d a b : ℝ} (hk : 0 ≤ cos θ / sin θ) (hd : 0 ≤ d) (ha : φ ≤ a)
    (hab : a ≤ b) : midArm θ φ d a ≤ midArm θ φ d b := by
  have := monotoneOn_Icc_of_hasDerivAt (f := midArm θ φ d) (a := φ) (b := b)
    (fun x _ => hasDerivAt_midArm θ φ d x) fun x hx => by
      have := mul_nonneg hk (midArm_nonneg (θ := θ) hd hx.1.le); linarith
  exact this ⟨ha, hab⟩ ⟨ha.trans hab, le_rfl⟩ hab


/-- The correction `κ` of the middle arm `F_m = F₁ + κ e^{kt}/s`, read off at `t = φ` from
`s F(φ) = f_I(φ) − τ`. -/
def kappaA41 (θ φ lam : ℝ) : ℝ :=
  exp (-(cos θ / sin θ * φ)) * (fI θ lam φ - tan (θ / 2) - sin θ * F1A θ φ)

/-- **Lemma A.4.1** (correction to the one-phase arm), the statement: at the solution of
Theorem 10.5.1, i.e. for `φ* < θ ≤ π/2` and a root `(φ, ψ, λ)`, `0 ≤ s(1 + c)κ < 1/7`.
It is proved as `lemmaA41`. -/
def LemmaA41 : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, GerverTypeRoot θ φ ψ lam →
    0 ≤ sin θ * (1 + cos θ) * kappaA41 θ φ lam ∧
      sin θ * (1 + cos θ) * kappaA41 θ φ lam < 1 / 7

/-- **The estimate (A.10)** closing the proof of Lemma A.4.1. Let `0 < s`, `0 ≤ c < 1`,
`s² + c² = 1`, `0 ≤ φ` with `p = sφ/(1 − c) < 1/16`, and `κ ≥ 0`. If
`0 = P₀(φ) + κ D_φ − δ(ℓ) sin φ` with `δ(ℓ) ≤ 0 ≤ sin φ`, `−P₀(φ) ≤ 2φ/s` and
`D_φ ≥ s(1 − 2p)`, then `s(1 + c)κ < 1/7`. -/
theorem lemmaA41_estimate {s c φ κ P D δ sφ : ℝ} (hs : 0 < s) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hsc : s ^ 2 + c ^ 2 = 1) (hφ : 0 ≤ φ) (hp : s * φ / (1 - c) < 1 / 16) (hκ : 0 ≤ κ)
    (heq : 0 = P + κ * D - δ * sφ) (hδ : δ ≤ 0) (hsφ : 0 ≤ sφ) (hP : -P ≤ 2 * φ / s)
    (hD : s * (1 - 2 * (s * φ / (1 - c))) ≤ D) : s * (1 + c) * κ < 1 / 7 := by
  set p := s * φ / (1 - c) with hpdef
  have h1c : 0 < 1 - c := by linarith
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg hs.le hφ) h1c.le
  -- `(1 + c) φ / s = p`
  have hpe : (1 + c) * φ = p * s := by
    rw [hpdef]; field_simp; nlinarith [hsc]
  have hD0 : 0 < s * (1 - 2 * p) := mul_pos hs (by linarith)
  -- `κ D_φ ≤ −P₀(φ) ≤ 2φ/s`
  have hκD : κ * D ≤ 2 * φ / s := by nlinarith [mul_nonneg (neg_nonneg.2 hδ) hsφ]
  have hκD' : κ * (s * (1 - 2 * p)) ≤ 2 * φ / s :=
    (mul_le_mul_of_nonneg_left hD hκ).trans hκD
  -- multiply by `s(1 + c)/(s(1 − 2p))`
  have key : s * (1 + c) * κ * (1 - 2 * p) ≤ 2 * p := by
    have h := mul_le_mul_of_nonneg_left hκD' (show 0 ≤ 1 + c by linarith)
    rw [show (1 + c) * (2 * φ / s) = 2 * ((1 + c) * φ) / s by ring, hpe,
      show 2 * (p * s) / s = 2 * p by field_simp] at h
    nlinarith
  by_contra hge
  push Not at hge
  nlinarith

/-- The middle profile `F_m(t) = F₁(t) + κ e^{kt}/s` of Section A.1.1. -/
def FmA (θ φ lam t : ℝ) : ℝ := F1A θ t + kappaA41 θ φ lam * exp (cos θ / sin θ * t) / sin θ

/-- The phase-IV correction at the last cut, `δ(ℓ) = s F(χ) − s F_m(χ)` with `ℓ = ψ − φ`,
`χ = θ − φ` and `s F(χ) = f(χ) − τ` (Proposition 10.2.2, as used in Section A.2). -/
def deltaA (θ φ ψ lam : ℝ) : ℝ :=
  fivePhaseArm θ φ ψ lam (θ - φ) - tan (θ / 2) - sin θ * FmA θ φ lam (θ - φ)

/-- `f₁ = τ + s F₁`. -/
def f1A (θ t : ℝ) : ℝ := tan (θ / 2) + sin θ * F1A θ t

/-- `P₀(t) = sin(θ − t) f₁(t) − sin t f₁(θ − t) − ½(1 + cos t)`, the residual of (P) on the
one-phase profile (proof of Lemma A.4.1). -/
def P0A (θ t : ℝ) : ℝ := sin (θ - t) * f1A θ t - sin t * f1A θ (θ - t) - (1 + cos t) / 2

/-- `D_t = E(t) − E(θ − t)` with `E(t) = e^{kt} sin(θ − t)`, the primitive (A.4). -/
def DA (θ t : ℝ) : ℝ :=
  exp (cos θ / sin θ * t) * sin (θ - t) - exp (cos θ / sin θ * (θ - t)) * sin t

/-- `f₁ = τ + G₁`. -/
theorem f1A_eq {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) : f1A θ t = tan (θ / 2) + G1 θ t := by
  rw [f1A, F1A_eq hs, F1, mul_div_cancel₀ _ hs]

/-- `−cos(θ − t) + k sin(θ − t) = −sin t/s`. -/
theorem trig_a {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    -cos (θ - t) + cos θ / sin θ * sin (θ - t) = -sin t / sin θ := by
  rw [sin_sub, cos_sub]
  field_simp
  linear_combination (-sin t) * sin_sq_add_cos_sq θ

/-- `−cos t + k sin t = −sin(θ − t)/s`. -/
theorem trig_b {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    -cos t + cos θ / sin θ * sin t = -sin (θ - t) / sin θ := by
  rw [sin_sub]
  field_simp
  ring

/-- `τ (cos(θ − t) + cos t) = sin(θ − t) + sin t`. -/
theorem trig_c {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    -tan (θ / 2) * (cos (θ - t) + cos t) + sin (θ - t) + sin t = 0 := by
  rw [tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination (cos t) * sin_sq_add_cos_sq θ

/-- `τ (sin(θ − φ) − sin φ) = cos φ − cos(θ − φ)`. -/
theorem trig_d {θ : ℝ} (hs : sin θ ≠ 0) (φ : ℝ) :
    tan (θ / 2) * (sin (θ - φ) - sin φ) = cos φ - cos (θ - φ) := by
  rw [tan_half_eq hs, sin_sub, cos_sub]
  field_simp
  linear_combination (sin φ) * sin_sq_add_cos_sq θ

/-- `−P₀′(t) = (F₁(t) − ½) sin t + F₁(θ − t) sin(θ − t)`, written with `G₁ = s F₁`. -/
theorem hasDerivAt_P0A {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (P0A θ)
      (-((G1 θ t * sin t + G1 θ (θ - t) * sin (θ - t)) / sin θ) + sin t / 2) t := by
  have e : P0A θ = fun t => sin (θ - t) * (tan (θ / 2) + G1 θ t) -
      sin t * (tan (θ / 2) + G1 θ (θ - t)) - (1 + cos t) / 2 := by
    funext t; rw [P0A, f1A_eq hs, f1A_eq hs]
  rw [e]
  have hsub : HasDerivAt (fun t => θ - t) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub θ
  have h1 : HasDerivAt (fun t => sin (θ - t)) (cos (θ - t) * -1) t := hsub.sin
  have h2 := (hasDerivAt_G1 θ t).const_add (tan (θ / 2))
  have h3 : HasDerivAt (fun t => tan (θ / 2) + G1 θ (θ - t))
      ((cos θ / sin θ * G1 θ (θ - t) + 1) * -1) t :=
    ((hasDerivAt_G1 θ (θ - t)).comp t hsub).const_add _
  have h5 := ((hasDerivAt_cos t).const_add 1).div_const 2
  refine (((h1.mul h2).sub ((hasDerivAt_sin t).mul h3)).sub h5).congr_deriv ?_
  linear_combination G1 θ t * trig_a hs t + G1 θ (θ - t) * trig_b hs t + trig_c hs t

/-- `−D_t′ = (e^{kt} sin t + e^{k(θ−t)} sin(θ − t))/s`, from `E′(t) = −e^{kt} sin t/s`. -/
theorem hasDerivAt_DA {θ : ℝ} (hs : sin θ ≠ 0) (t : ℝ) :
    HasDerivAt (DA θ)
      (-((exp (cos θ / sin θ * t) * sin t +
        exp (cos θ / sin θ * (θ - t)) * sin (θ - t)) / sin θ)) t := by
  have hsub : HasDerivAt (fun t => θ - t) (-1) t := by
    simpa using (hasDerivAt_id' t).const_sub θ
  have h1 : HasDerivAt (fun t => sin (θ - t)) (cos (θ - t) * -1) t := hsub.sin
  have hE1 : HasDerivAt (fun t => exp (cos θ / sin θ * t))
      (exp (cos θ / sin θ * t) * (cos θ / sin θ * 1)) t :=
    ((hasDerivAt_id' t).const_mul _).exp
  have hE2 : HasDerivAt (fun t => exp (cos θ / sin θ * (θ - t)))
      (exp (cos θ / sin θ * (θ - t)) * (cos θ / sin θ * -1)) t :=
    (hsub.const_mul _).exp
  refine ((hE1.mul h1).sub (hE2.mul (hasDerivAt_sin t))).congr_deriv ?_
  linear_combination exp (cos θ / sin θ * t) * trig_a hs t +
    exp (cos θ / sin θ * (θ - t)) * trig_b hs t

/-- `P₀(0) = 0`. -/
theorem P0A_zero {θ : ℝ} (hs : sin θ ≠ 0) : P0A θ 0 = 0 := by
  rw [P0A, f1A_eq hs, G1_zero, tan_half_eq hs]
  simp only [sub_zero, sin_zero, cos_zero, zero_mul, sub_zero]
  field_simp
  ring

/-- `D₀ = s`. -/
theorem DA_zero (θ : ℝ) : DA θ 0 = sin θ := by
  simp [DA]

/-- **The corrected equation**, in the offset `d = f(φ) − τ`: with `κ = e^{−kφ}(d − s F₁(φ))`
and `δ(ℓ) = s F(χ) − s F_m(χ)`, the continuity equation (P) reads
`0 = P₀(φ) + κ D_φ − δ(ℓ) sin φ`. -/
theorem corrected_aux {θ φ ψ : ℝ} (hs : sin θ ≠ 0)
    (hm : sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ ≠ 0) :
    0 = P0A θ φ + exp (-(cos θ / sin θ * φ)) * (dOf θ φ ψ - G1 θ φ) * DA θ φ -
      (armIV θ φ ψ (dOf θ φ ψ) (θ - φ) - midArm θ φ (dOf θ φ ψ) (θ - φ)) * sin φ := by
  have hdm : dOf θ φ ψ * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) =
      Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2 := by
    rw [dOf, div_mul_cancel₀ _ hm]
  have hmid := midArm_eq θ φ (dOf θ φ ψ) (θ - φ)
  have he1 : exp (-(cos θ / sin θ * φ)) * exp (cos θ / sin θ * φ) = 1 := by
    rw [← exp_add]; simp
  have he2 := exp_restart (cos θ / sin θ) φ (θ - φ)
  rw [P0A, f1A_eq hs, f1A_eq hs, DA, armIV, hmid]
  linear_combination (-(dOf θ φ ψ - G1 θ φ) * sin (θ - φ)) * he1 +
    ((dOf θ φ ψ - G1 θ φ) * sin φ) * he2 - trig_d hs φ - hdm


/-- `κ ≥ 0` (Section A.3): `κ(0, ψ) = 0` and `κ_φ ≥ 0` along `0 ≤ φ`, `φ + ψ ≤ θ/2`. -/
theorem kappa_nonneg_aux {θ φ ψ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφ : 0 ≤ φ)
    (hφψ : φ ≤ ψ) (hsum : φ + ψ ≤ θ / 2) :
    0 ≤ exp (-(cos θ / sin θ * φ)) * (dOf θ φ ψ - G1 θ φ) := by
  have hθπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ hθπ
  have hm : ∀ x ∈ Icc 0 φ, 0 < sin (θ - x) - Bcoef θ x ψ (θ - x) * sin x := fun x hx => by
    have := slope_pos_tri hθ₀ hθπ (p := (x, ψ))
      ⟨hx.1, by linarith [hx.2], by linarith, by linarith [hx.2]⟩
    simpa using this
  have hder : ∀ x ∈ Icc 0 φ, HasDerivAt (fun x => exp (-(cos θ / sin θ * x)) *
      (dOf θ x ψ - G1 θ x)) (exp (-(cos θ / sin θ * x)) *
        ((dOf θ x ψ * sin x / 2 + (dOf θ x ψ * Bcoef θ x ψ (θ - x) + Ccoef θ x ψ (θ - x)) *
          sin (θ - x)) / (sin θ * (sin (θ - x) - Bcoef θ x ψ (θ - x) * sin x)))) x := by
    intro x hx
    have hD := hasDerivAt_dOf (ψ := ψ) (φ := x) hs.ne' (hm x hx).ne'
    have hG := hasDerivAt_G1 θ x
    have hE : HasDerivAt (fun x => exp (-(cos θ / sin θ * x)))
        (exp (-(cos θ / sin θ * x)) * -(cos θ / sin θ * 1)) x :=
      ((hasDerivAt_id' x).const_mul _).neg.exp
    refine (hE.mul (hD.sub hG)).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have hnn : ∀ x ∈ Ioo 0 φ, 0 ≤ exp (-(cos θ / sin θ * x)) *
      ((dOf θ x ψ * sin x / 2 + (dOf θ x ψ * Bcoef θ x ψ (θ - x) + Ccoef θ x ψ (θ - x)) *
          sin (θ - x)) / (sin θ * (sin (θ - x) - Bcoef θ x ψ (θ - x) * sin x))) := by
    intro x hx
    have hx' : x ∈ Icc 0 φ := Ioo_subset_Icc_self hx
    have hB := Bcoef_pos hs (φ := x) (ψ := ψ) (by linarith [hx.2])
    have hC := Ccoef_nonneg hs (φ := x) (ψ := ψ) (by linarith [hx.2]) (by linarith)
    have hsx : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le (by linarith [hx.2])
    have hsχ : 0 ≤ sin (θ - x) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2]) (by linarith [hx.1])
    have hcχ : 0 ≤ cos (θ - x) :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hx.2, pi_pos], by linarith [hx.1]⟩
    have hd : 0 ≤ dOf θ x ψ := by
      rw [dOf]; refine div_nonneg ?_ (hm x hx').le
      have := cos_le_one x; have := mul_nonneg hC hsx; linarith
    have hnum : 0 ≤ dOf θ x ψ * sin x / 2 +
        (dOf θ x ψ * Bcoef θ x ψ (θ - x) + Ccoef θ x ψ (θ - x)) * sin (θ - x) := by
      have := mul_nonneg hd hsx
      have := mul_nonneg (add_nonneg (mul_nonneg hd hB.le) hC) hsχ
      linarith
    exact mul_nonneg (exp_pos _).le (div_nonneg hnum (mul_pos hs (hm x hx')).le)
  have h0 := monotoneOn_Icc_of_hasDerivAt hder hnn ⟨le_rfl, hφ⟩ ⟨hφ, le_rfl⟩ hφ
  simpa [dOf_zero, G1_zero] using h0

/-- `δ ≤ 0` (Step 5 of Section A.2): when `F(ψ) ≤ 1` we have `G ≤ 1` on phase IV, so
`δ′ = kδ + (G − 1)/2` and `δ(0) = 0` give `δ(ℓ) ≤ 0`. -/
theorem delta_nonpos_aux {θ φ ψ d : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) (hφψ : φ ≤ ψ)
    (hd : 0 ≤ d) (hh : midArm θ φ d ψ ≤ sin θ) :
    armIV θ φ ψ d (θ - φ) - midArm θ φ d (θ - φ) ≤ 0 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ⟩
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  have hder : ∀ x ∈ Icc (θ - ψ) (θ - φ), HasDerivAt (fun x => -(exp (-(cos θ / sin θ * x)) *
      (armIV θ φ ψ d x - midArm θ φ d x)))
      (exp (-(cos θ / sin θ * x)) * (1 / 2 - midArm θ φ d (θ - x) / (2 * sin θ))) x := by
    intro x _
    have hE : HasDerivAt (fun x => exp (-(cos θ / sin θ * x)))
        (exp (-(cos θ / sin θ * x)) * -(cos θ / sin θ * 1)) x :=
      ((hasDerivAt_id' x).const_mul _).neg.exp
    refine (hE.mul ((hasDerivAt_armIV θ φ ψ d x).sub (hasDerivAt_midArm θ φ d x))).neg
      |>.congr_deriv ?_
    simp only [Pi.sub_apply]; rw [armIVd]; ring
  have hnn : ∀ x ∈ Ioo (θ - ψ) (θ - φ),
      0 ≤ exp (-(cos θ / sin θ * x)) * (1 / 2 - midArm θ φ d (θ - x) / (2 * sin θ)) := by
    intro x hx
    have h1 : midArm θ φ d (θ - x) ≤ midArm θ φ d ψ :=
      midArm_mono hk hd (by linarith [hx.2]) (by linarith [hx.1])
    have h2 : midArm θ φ d (θ - x) / (2 * sin θ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact mul_nonneg (exp_pos _).le (by linarith)
  have h0 := monotoneOn_Icc_of_hasDerivAt hder hnn ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    (by linarith : θ - ψ ≤ θ - φ)
  simp only [armIV_junction, sub_self, mul_zero, neg_zero] at h0
  have := exp_pos (-(cos θ / sin θ * (θ - φ)))
  nlinarith

/-- **Lemma A.1.2** (the one-phase endpoint), the parts used here: for `φ* < θ ≤ π/2`,
`c < c◦ = (√3 − 1)/2`, `s² F₁(θ) = 2 + s N₁(θ) ≤ 2` and `e^{kθ} ≤ 1 + 2c − c²`. Here
`N₁(θ) = N(0, 0)` (`Nres θ 0 0`). -/
theorem lemmaA12 {θ : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2) :
    cos θ < (√3 - 1) / 2 ∧
      sin θ ^ 2 * F1A θ θ = 2 + sin θ * Nres θ 0 0 ∧ sin θ ^ 2 * F1A θ θ ≤ 2 ∧
      exp (cos θ / sin θ * θ) ≤ 1 + 2 * cos θ - cos θ ^ 2 := by
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc := Acute.cos_lt_of_φStar_lt hθ h1
  have h3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have he : sin θ ^ 2 * F1A θ θ = 2 + sin θ * Nres θ 0 0 := by
    rw [Nres_origin hs.ne' hθ₀.le, F1A_eq hs.ne', F1, mul_div_cancel₀ _ hs.ne', pow_two,
      mul_assoc, mul_div_cancel₀ _ hs.ne', sin_mul_G1 hs.ne']
    ring
  have hN := Nres_origin_neg hθ₀ h1 (fun h => zeta_neg_of_gt θ hθ h)
  refine ⟨by linarith, he, by rw [he]; nlinarith, ?_⟩
  rcases h1.lt_or_eq with hlt | heq
  · have hz := zeta_neg_of_gt θ hθ hlt
    have hc0 : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
    have hpos : 0 < 1 + 2 * cos θ - cos θ ^ 2 := by nlinarith [cos_le_one θ]
    rw [← exp_log hpos]
    exact exp_le_exp.2 (by linarith [mul_comm θ (cos θ / sin θ)])
  · subst heq; simp


/-! ## The arm bounds on `[0, φ]` -/

/-- The first arm bound of (A.9): `F₁(t) ≤ 1/2` on `[0, φ]`, i.e. `s²(1 − 2F₁(t)) ≥ 0`, from
`sφ ≤ (1 − c)³/12` (A.7), `c < 0.366` and `e^{kθ} ≤ 1 + 2c − c²` (Lemma A.1.2). -/
theorem G1_le_half {θ φ t : ℝ} (hs : 0 < sin θ) (hc : 0 ≤ cos θ) (hc366 : cos θ < 0.366)
    (hE : exp (cos θ / sin θ * θ) ≤ 1 + 2 * cos θ - cos θ ^ 2)
    (hcub : sin θ * φ ≤ (1 - cos θ) ^ 3 / 12) (ht0 : 0 ≤ t) (htφ : t ≤ φ) (hφθ : φ ≤ θ) :
    G1 θ t ≤ sin θ / 2 := by
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  set c := cos θ with hcdef
  set s := sin θ with hsdef
  have hsc : s ^ 2 = 1 - c ^ 2 := by rw [hsdef, hcdef]; linarith [sin_sq_add_cos_sq θ]
  set E := 1 + 2 * c - c ^ 2 with hEdef
  have hE0 : 0 ≤ E := by nlinarith
  -- `F₀(t) ≤ t e^{kt} ≤ φ E`
  have hF : F0 θ 0 t ≤ φ * E := by
    have h1 := F0_le hk ht0
    have h2 : exp (c / s * t) ≤ E :=
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (htφ.trans hφθ) hk)).trans hE
    have h3 := exp_pos (c / s * t)
    calc F0 θ 0 t ≤ t * exp (c / s * t) := h1
      _ ≤ φ * E := mul_le_mul htφ h2 h3.le (by linarith)
  have h12 : 12 * (1 + c) * φ ≤ (1 - c) ^ 2 * s := by
    have : 12 * (1 + c) * φ * s ≤ (1 - c) ^ 2 * s * s := by
      have e : (1 - c) ^ 2 * s * s = (1 - c) ^ 3 * (1 + c) := by rw [mul_assoc, ← pow_two, hsc]; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hcub (by linarith : (0 : ℝ) ≤ 12 * (1 + c))]
    exact le_of_mul_le_mul_right this hs
  have hX : F0 θ 0 t / s ≤ (1 - c) ^ 2 * E / (12 * (1 + c)) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    have := mul_le_mul_of_nonneg_right h12 hE0
    nlinarith
  have hpoly : c + (1 - c) ^ 2 * E / (12 * (1 + c)) ≤ s ^ 2 / 2 := by
    rw [hsc, ← sub_nonneg]
    have e : (1 - c ^ 2) / 2 - (c + (1 - c) ^ 2 * E / (12 * (1 + c))) =
        (5 - 6 * c - 14 * c ^ 2 - 10 * c ^ 3 + c ^ 4) / (12 * (1 + c)) := by
      rw [hEdef]; field_simp; ring
    rw [e]
    refine div_nonneg ?_ (by positivity)
    nlinarith [mul_nonneg hc hc, mul_nonneg (mul_nonneg hc hc) hc, pow_nonneg hc 4]
  have hG := sin_mul_G1 hs.ne' t
  rw [← hsdef, ← hcdef] at hG
  have : s * G1 θ t ≤ s * (s / 2) := by nlinarith
  exact le_of_mul_le_mul_left this hs

/-- The bound on `P₀′` of the proof of Lemma A.4.1: for `0 ≤ t ≤ φ`,
`−P₀′(t) = (F₁(t) − ½) sin t + F₁(θ − t) sin(θ − t) ≤ s F₁(θ) ≤ 2/s`. -/
theorem neg_deriv_P0A_le {θ φ t : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hcub : sin θ * φ ≤ (1 - cos θ) ^ 3 / 12) (ht0 : 0 ≤ t) (htφ : t ≤ φ) (hφθ : φ ≤ θ) :
    (G1 θ t * sin t + G1 θ (θ - t) * sin (θ - t)) / sin θ - sin t / 2 ≤
        sin θ * F1A θ θ ∧ sin θ * F1A θ θ ≤ 2 / sin θ := by
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  obtain ⟨-, -, hA2, hE⟩ := lemmaA12 hθ h1
  have hc366 := Acute.cos_lt_of_φStar_lt hθ h1
  have hsF : sin θ * F1A θ θ = G1 θ θ := by rw [F1A_eq hs.ne', F1, mul_div_cancel₀ _ hs.ne']
  rw [hsF]
  have hGt := G1_le_half hs hc hc366 hE hcub ht0 htφ hφθ
  have hsint : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
  have hsχ0 : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsχ : sin (θ - t) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 (by linarith)
  have hGχ0 := G1_nonneg hk (show 0 ≤ θ - t by linarith)
  have hGχ := G1_mono hk (show 0 ≤ θ - t by linarith) (show θ - t ≤ θ by linarith)
  have hGθ0 := G1_nonneg hk hθ₀.le
  constructor
  · have h1' : G1 θ t * sin t ≤ sin θ / 2 * sin t := mul_le_mul_of_nonneg_right hGt hsint
    have h2' : G1 θ (θ - t) * sin (θ - t) ≤ G1 θ θ * sin θ :=
      mul_le_mul hGχ hsχ hsχ0 hGθ0
    have e : (sin θ / 2 * sin t + G1 θ θ * sin θ) / sin θ - sin t / 2 = G1 θ θ := by
      field_simp; ring
    have := div_le_div_of_nonneg_right (add_le_add h1' h2') hs.le
    linarith
  · rw [le_div_iff₀ hs]
    have : sin θ ^ 2 * F1A θ θ = sin θ * G1 θ θ := by rw [pow_two, mul_assoc, hsF]
    linarith

/-- The bound on `D_t`: `−D_t′ ≤ e^{kt} + e^{k(θ−t)} ≤ 1 + E ≤ 2(1 + c)` on `[0, θ]`. -/
theorem neg_deriv_DA_le {θ t : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2) (ht0 : 0 ≤ t)
    (htθ : t ≤ θ) :
    (exp (cos θ / sin θ * t) * sin t + exp (cos θ / sin θ * (θ - t)) * sin (θ - t)) /
      sin θ ≤ 2 * (1 + cos θ) := by
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩
  have hk : 0 ≤ cos θ / sin θ := div_nonneg hc hs.le
  obtain ⟨-, -, -, hE⟩ := lemmaA12 hθ h1
  have hsint : sin t ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 htθ
  have hsχ : sin (θ - t) ≤ sin θ :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h1 (by linarith)
  have hsint0 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
  have hsχ0 : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  set e1 := exp (cos θ / sin θ * t)
  set e2 := exp (cos θ / sin θ * (θ - t))
  have he1 : 1 ≤ e1 := one_le_exp (mul_nonneg hk ht0)
  have he2 : 1 ≤ e2 := one_le_exp (mul_nonneg hk (by linarith))
  have he12 : e1 * e2 = exp (cos θ / sin θ * θ) := by rw [← exp_add]; ring_nf
  have hconv : e1 + e2 ≤ 1 + exp (cos θ / sin θ * θ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he1) (sub_nonneg.2 he2)]
  rw [div_le_iff₀ hs]
  have := mul_le_mul_of_nonneg_left hsint (by linarith : (0 : ℝ) ≤ e1)
  have := mul_le_mul_of_nonneg_left hsχ (by linarith : (0 : ℝ) ≤ e2)
  have : e1 + e2 ≤ 2 * (1 + cos θ) := by nlinarith [cos_le_one θ]
  nlinarith


/-! ## At the solution of Theorem 10.5.1 -/

/-- What we use about a five-phase root: the cut system, (V1), the bounds (A.7) of
Theorem 10.5.1 and the contact sign `F(ψ) < 1` of Step 5 of Section A.2. -/
theorem root_facts {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    Tri θ φ ψ ∧ φ + ψ < θ / 2 ∧ lam = lamOf θ φ ψ ∧
      sin θ * φ ≤ (1 - cos θ) ^ 3 / 12 ∧ sin θ * φ < (1 - cos θ) / 16 ∧
      midArm θ φ (dOf θ φ ψ) ψ < sin θ := by
  have hθ₀ : 0 < θ := φStar_pos'.trans hθ
  have hct : acuteTriple θ (φ, ψ, lam) := hroot
  obtain ⟨hcs, hlam⟩ := (acuteTriple_iff h1 _).mp hct
  obtain ⟨hφ, hφψ, hψ, hN, hT⟩ := (cutSystem_iff hθ₀ h1 _ _).mp hcs
  have hTri : Tri θ φ ψ := ⟨hθ₀, h1, hφ, hφψ, hψ⟩
  obtain ⟨φ', ψ', lam', hr', b1, b2, b3, -⟩ := Acute.thm1051Bounds θ hθ h1
  have hu := existsUnique_acuteTriple_of_hyp h1 (Acute.skeletonHyp_of hθ h1)
  have heq : (φ, ψ, lam) = (φ', ψ', lam') := hu.unique hct hr'
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  exact ⟨hTri, Acute.root_sum_lt hθ h1 hroot, hlam, b1.trans b2, b3, contact_h hTri hT hN⟩

/-- `κ` in the offset `d = f(φ) − τ` of (P). -/
theorem kappaA41_eq {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    kappaA41 θ φ lam = exp (-(cos θ / sin θ * φ)) * (dOf θ φ ψ - G1 θ φ) := by
  obtain ⟨hTri, -, hlam, -⟩ := root_facts hθ h1 hroot
  rw [kappaA41, hlam, fI_lamOf_sub hTri.hsφ.ne', F1A_eq hTri.hs.ne', F1,
    mul_div_cancel₀ _ hTri.hs.ne']

/-- `δ(ℓ)` in the offset `d`: the phase-IV arm minus the continued middle arm at `χ`. -/
theorem deltaA_eq {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    deltaA θ φ ψ lam =
      armIV θ φ ψ (dOf θ φ ψ) (θ - φ) - midArm θ φ (dOf θ φ ψ) (θ - φ) := by
  obtain ⟨hTri, -, hlam, -⟩ := root_facts hθ h1 hroot
  have hs := hTri.hs.ne'
  have hd : fI θ lam φ - tan (θ / 2) = dOf θ φ ψ := by
    rw [hlam]; exact fI_lamOf_sub hTri.hsφ.ne'
  have hF := fivePhaseArm_eq_Fx (ψ := ψ) (lam := lam) hs
    (show φ < θ - φ by linarith [hTri.φψ, hTri.ψlt]) le_rfl
  rw [hd, Fx_eq_armIV (show θ - ψ ≤ θ - φ by linarith [hTri.φψ]), div_left_inj' hs] at hF
  rw [deltaA, sub_sub, ← hF, FmA, kappaA41_eq hθ h1 hroot, F1A_eq hs, F1, mul_add,
    mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs, midArm_eq]
  linear_combination (-(dOf θ φ ψ - G1 θ φ)) * exp_restart (cos θ / sin θ) φ (θ - φ)

/-- **`κ ≥ 0`** (Section A.3) at the solution of Theorem 10.5.1. -/
theorem kappaA41_nonneg {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) : 0 ≤ kappaA41 θ φ lam := by
  obtain ⟨hTri, hsum, -⟩ := root_facts hθ h1 hroot
  rw [kappaA41_eq hθ h1 hroot]
  exact kappa_nonneg_aux hTri.θpos h1 hTri.φpos.le hTri.φψ.le hsum.le

/-- **`δ(ℓ) ≤ 0`** (from `F(ψ) < 1`, Step 5 of Section A.2) at the solution of
Theorem 10.5.1. -/
theorem deltaA_nonpos {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) : deltaA θ φ ψ lam ≤ 0 := by
  obtain ⟨hTri, -, -, -, -, hh⟩ := root_facts hθ h1 hroot
  rw [deltaA_eq hθ h1 hroot]
  exact delta_nonpos_aux hTri.θpos h1 hTri.φψ.le hTri.hd.le hh.le

/-- **The corrected equation** `0 = P₀(φ) + κ D_φ − δ(ℓ) sin φ` (from (P) and (A.4)) at the
solution of Theorem 10.5.1. -/
theorem correctedEq {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    0 = P0A θ φ + kappaA41 θ φ lam * DA θ φ - deltaA θ φ ψ lam * sin φ := by
  obtain ⟨hTri, -⟩ := root_facts hθ h1 hroot
  rw [kappaA41_eq hθ h1 hroot, deltaA_eq hθ h1 hroot]
  exact corrected_aux hTri.hs.ne' hTri.hslope.ne'

/-- **`−P₀(φ) ≤ 2φ/s`**, integrating the bound on `−P₀′` from `P₀(0) = 0`. -/
theorem neg_P0A_le {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) : -P0A θ φ ≤ 2 * φ / sin θ := by
  obtain ⟨hTri, hsum, -, hcub, -⟩ := root_facts hθ h1 hroot
  have hs := hTri.hs
  have hφ := hTri.φpos
  have hder : ∀ x ∈ Icc 0 φ, HasDerivAt (fun t => P0A θ t + 2 / sin θ * t)
      (-((G1 θ x * sin x + G1 θ (θ - x) * sin (θ - x)) / sin θ) + sin x / 2 +
        2 / sin θ * 1) x :=
    fun x _ => (hasDerivAt_P0A hs.ne' x).add ((hasDerivAt_id' x).const_mul _)
  have hnn : ∀ x ∈ Ioo 0 φ, 0 ≤ -((G1 θ x * sin x + G1 θ (θ - x) * sin (θ - x)) / sin θ) +
      sin x / 2 + 2 / sin θ * 1 := by
    intro x hx
    obtain ⟨ha, hb⟩ := neg_deriv_P0A_le hθ h1 hcub hx.1.le hx.2.le (by linarith [hTri.φψ])
    linarith
  have h0 := monotoneOn_Icc_of_hasDerivAt hder hnn ⟨le_rfl, hφ.le⟩ ⟨hφ.le, le_rfl⟩ hφ.le
  simp only [P0A_zero hs.ne', mul_zero, add_zero] at h0
  have : 2 / sin θ * φ = 2 * φ / sin θ := by ring
  linarith

/-- **`D_φ ≥ s(1 − 2p)`** with `p = sφ/(1 − c) = (1 + c)φ/s`, from `D₀ = s`. -/
theorem DA_ge {θ φ ψ lam : ℝ} (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    sin θ * (1 - 2 * (sin θ * φ / (1 - cos θ))) ≤ DA θ φ := by
  obtain ⟨hTri, hsum, -⟩ := root_facts hθ h1 hroot
  have hs := hTri.hs
  have hφ := hTri.φpos
  have hc1 : cos θ < 1 := by linarith [Acute.cos_lt_of_φStar_lt hθ h1]
  have hder : ∀ x ∈ Icc 0 φ, HasDerivAt (fun t => DA θ t + 2 * (1 + cos θ) * t)
      (-((exp (cos θ / sin θ * x) * sin x + exp (cos θ / sin θ * (θ - x)) * sin (θ - x)) /
        sin θ) + 2 * (1 + cos θ) * 1) x :=
    fun x _ => (hasDerivAt_DA hs.ne' x).add ((hasDerivAt_id' x).const_mul _)
  have hnn : ∀ x ∈ Ioo 0 φ, 0 ≤ -((exp (cos θ / sin θ * x) * sin x +
      exp (cos θ / sin θ * (θ - x)) * sin (θ - x)) / sin θ) + 2 * (1 + cos θ) * 1 := by
    intro x hx
    have := neg_deriv_DA_le hθ h1 hx.1.le (by linarith [hx.2, hTri.φψ])
    linarith
  have h0 := monotoneOn_Icc_of_hasDerivAt hder hnn ⟨le_rfl, hφ.le⟩ ⟨hφ.le, le_rfl⟩ hφ.le
  simp only [DA_zero, mul_zero, add_zero] at h0
  have e : sin θ * (1 - 2 * (sin θ * φ / (1 - cos θ))) = sin θ - 2 * (1 + cos θ) * φ := by
    have h1c : (1 - cos θ) ≠ 0 := by linarith
    field_simp
    linear_combination (-2 * φ) * sin_sq_add_cos_sq θ
  rw [e]
  linarith

/-- **Lemma A.4.1** (correction to the one-phase arm). At the solution of Theorem 10.5.1,
`0 ≤ s(1 + c)κ < 1/7`. -/
theorem lemmaA41 : LemmaA41 := by
  intro θ hθ h1 φ ψ lam hroot
  obtain ⟨hTri, -, -, -, h16, -⟩ := root_facts hθ h1 hroot
  have hs := hTri.hs
  have hc := hTri.hc
  have hc1 : cos θ < 1 := by linarith [Acute.cos_lt_of_φStar_lt hθ h1]
  have hκ := kappaA41_nonneg hθ h1 hroot
  refine ⟨mul_nonneg (mul_nonneg hs.le (by linarith)) hκ, ?_⟩
  refine lemmaA41_estimate hs hc hc1 (sin_sq_add_cos_sq θ) hTri.φpos.le ?_ hκ
    (correctedEq hθ h1 hroot) (deltaA_nonpos hθ h1 hroot) hTri.hsφ.le
    (neg_P0A_le hθ h1 hroot) (DA_ge hθ h1 hroot)
  rw [div_lt_iff₀ (by linarith)]
  linarith

end AngledSofa.Paper.LA41
