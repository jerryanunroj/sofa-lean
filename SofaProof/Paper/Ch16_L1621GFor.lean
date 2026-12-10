import SofaProof.Paper.Ch16_L1621GVar
import SofaProof.FiveSofa.L1621LemMain

/-!
# Lemma 16.2.1 at general lengths, part 3: the forcing of the variation

In `θ`-units (the paper's dot is `s² ∂_θ`), with `a = −cos θ`, `s = sin θ`, `k = a/s` and
`P = s X`, the proof of Lemma 16.2.1 writes

* `Ṗ = e^{-kx} ṗ − j` with `j(x) = ∫₀^x e^{-k(x-t)} P(t) dt` (`dXA_formula`; in `θ`-units
  `s ∂_θ X = a X + e^{-kx} ṗ − j/s²`, where `ṗ = ∂_θ (s u)`);
* the forcing of `y = ∂_θ Y` before the cut is `(R − e^{-kx} ṗ/2)/s²` with
  `R = Y − a/2 − a X + r² j/2` (`hasDerivAt_dYA1_R`), and after the cut it is `(Y − a)/s²`;
* (16.13): `r² j(x) ≥ (X(x)² − u²)/2` (`cheb_XA`, the same ODE comparison as
  `FiveSofa.L1621.cheb1613`), so `R ≥ Y − a` before the cut (`R_ge`), by `u + a < 1/2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1621G

open Real Set Filter Topology intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622 AngledSofa.ObtuseFive

variable {L d : ℝ}

/-- The integral `j(x) = ∫₀^x e^{-k(x-t)} P(t) dt` of the proof of Lemma 16.2.1, with `P = s X`,
written as `e^{-kx} ∫₀^x e^{kt} P(t) dt`. -/
def jA (L d θ x : ℝ) : ℝ :=
  exp (-(-cos θ / sin θ) * x) *
    ∫ t in (0 : ℝ)..x, exp (-cos θ / sin θ * t) * (sin θ * XA L d θ t)

theorem jA_eq (L d θ x : ℝ) :
    jA L d θ x = ∫ t in (0 : ℝ)..x, exp (-(-cos θ / sin θ) * (x - t)) * (sin θ * XA L d θ t) := by
  unfold jA
  rw [← integral_const_mul]
  refine integral_congr fun t _ => ?_
  rw [show -(-cos θ / sin θ) * (x - t) = -(-cos θ / sin θ) * x + -cos θ / sin θ * t by ring,
    exp_add]
  ring

theorem continuous_XA {θ : ℝ} (hs : sin θ ≠ 0) : Continuous (XA L d θ) :=
  continuous_Xu hs _

theorem hasDerivAt_jA {θ : ℝ} (hs : sin θ ≠ 0) (x : ℝ) :
    HasDerivAt (jA L d θ) (sin θ * XA L d θ x - -cos θ / sin θ * jA L d θ x) x := by
  set κ := -cos θ / sin θ with hκ
  have hc : Continuous fun t => exp (κ * t) * (sin θ * XA L d θ t) := by
    have := continuous_XA (L := L) (d := d) hs; fun_prop
  have hI := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : HasDerivAt (fun x => exp (-κ * x)) (exp (-κ * x) * (-κ)) x := by
    simpa using ((hasDerivAt_id x).const_mul (-κ)).exp
  refine (he.mul hI).congr_deriv ?_
  have e : exp (-κ * x) * exp (κ * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  simp only [jA, ← hκ]
  linear_combination (sin θ * XA L d θ x) * e

theorem continuous_jA {θ : ℝ} (hs : sin θ ≠ 0) : Continuous (jA L d θ) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_jA hs x).continuousAt

theorem jA_zero (θ : ℝ) : jA L d θ 0 = 0 := by simp [jA]

/-- **`Ṗ = e^{-kx} ṗ − j`** (proof of Lemma 16.2.1), in `θ`-units:
`s ∂_θ X = a X + e^{-kx} ṗ − j/s²` with `ṗ = ∂_θ(s u) = cos θ · u + s u̇`. -/
theorem dXA_formula (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    sin θ * dXA L d θ x = -cos θ * XA L d θ x +
      exp (-(-cos θ / sin θ) * x) * (cos θ * uT L d θ + sin θ * deriv (uT L d) θ) -
        jA L d θ x / sin θ ^ 2 := by
  have hs := (sin_pos_Ud hθ).ne'
  set κ := -cos θ / sin θ with hκ
  set dp := cos θ * uT L d θ + sin θ * deriv (uT L d) θ with hdp
  set η : ℝ → ℝ := fun x => sin θ * dXA L d θ x - -cos θ * XA L d θ x -
    exp (-κ * x) * dp + jA L d θ x / sin θ ^ 2 with hη
  have he : ∀ x, HasDerivAt (fun x => exp (-κ * x)) (exp (-κ * x) * (-κ)) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (-κ)).exp
  have hd : ∀ x, HasDerivAt η (-κ * η x) x := by
    intro x
    have h := ((((hasDerivAt_dXA_x hL hLπ hθ x).const_mul (sin θ)).sub
      ((hasDerivAt_XA_x (L := L) (d := d) hs x).const_mul (-cos θ))).sub
      ((he x).mul_const dp)).add ((hasDerivAt_jA (L := L) (d := d) hs x).div_const (sin θ ^ 2))
    refine h.congr_deriv ?_
    simp only [hη, hκ]
    field_simp
    ring
  have h0 : η 0 = 0 := by
    simp only [hη, dXA_zero, jA_zero, mul_zero, exp_zero, one_mul, zero_div, add_zero, hdp]
    have : XA L d θ 0 = uT L d θ := Xu_zero _ _ _
    rw [this]; ring
  have := l1621_ode_zero hd h0 x
  simp only [hη] at this
  linarith

/-- **(16.13)** for the first arm: for `k ≥ 0` and `x ≥ 0`, `r² j(x) ≥ (X(x)² − u²)/2`. -/
theorem cheb_XA {θ : ℝ} (hs : 0 < sin θ) (hk : 0 ≤ -cos θ / sin θ) {x : ℝ} (hx : 0 ≤ x) :
    (XA L d θ x ^ 2 - uT L d θ ^ 2) / 2 ≤ jA L d θ x / sin θ ^ 2 := by
  set κ := -cos θ / sin θ with hκ
  set X := XA L d θ with hX
  set u := uT L d θ with hu
  have hX0 : X 0 = u := Xu_zero _ _ _
  have hXd : ∀ x, HasDerivAt X ((1 - -cos θ * X x) / sin θ) x := hasDerivAt_XA_x hs.ne'
  have hXc : Continuous X := continuous_XA hs.ne'
  set I : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, exp (κ * t) * X t with hI
  have hic : Continuous fun t => exp (κ * t) * X t := by fun_prop
  have hId : ∀ y, HasDerivAt I (exp (κ * y) * X y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hic.intervalIntegrable _ _)
      (hic.stronglyMeasurableAtFilter _ _) hic.continuousAt
  have he : ∀ y, HasDerivAt (fun y => exp (κ * y)) (exp (κ * y) * κ) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul κ).exp
  set Ψ : ℝ → ℝ := fun y => I y / sin θ - exp (κ * y) * ((X y) ^ 2 - u ^ 2) / 2 with hΨ
  have hΨd : ∀ y, HasDerivAt Ψ (exp (κ * y) * κ * ((X y) ^ 2 + u ^ 2) / 2) y := by
    intro y
    have h := ((hId y).div_const (sin θ)).sub
      (((he y).mul (((hXd y).pow 2).sub_const (u ^ 2))).div_const 2)
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, hκ]
    field_simp
    ring
  have hΨ0 : Ψ 0 = 0 := by
    simp only [hΨ, hI, intervalIntegral.integral_same, hX0, zero_div, sub_self, mul_zero]
  have hΨx := AngledSofa.ObtuseFive.nonneg_of_hasDerivAt (g := Ψ) hΨd hΨ0 (fun y _ =>
    div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le hk) (by positivity)) (by norm_num)) hx
  have hsI : sin θ * I x = ∫ t in (0 : ℝ)..x, exp (κ * t) * (sin θ * X t) := by
    simp only [hI]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    ring
  have hj : jA L d θ x = exp (-κ * x) * (sin θ * I x) := by
    rw [hsI]
    simp only [jA, ← hκ, ← hX]
  rw [hj]
  have e1 : exp (-κ * x) * exp (κ * x) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have hE := exp_pos (-κ * x)
  simp only [hΨ] at hΨx
  have h2 := mul_le_mul_of_nonneg_left hΨx hE.le
  have e2 : exp (-κ * x) * (sin θ * I x) / sin θ ^ 2 =
      exp (-κ * x) * (I x / sin θ - exp (κ * x) * ((X x) ^ 2 - u ^ 2) / 2) +
        (exp (-κ * x) * exp (κ * x)) * (((X x) ^ 2 - u ^ 2) / 2) := by
    field_simp; ring
  rw [e2, e1]
  linarith

/-- The forcing `R = Y − a/2 − a X + r² j/2` of the variation before the cut. -/
def RA (L d θ x : ℝ) : ℝ :=
  YA1 L d θ x - -cos θ / 2 - -cos θ * XA L d θ x + jA L d θ x / (2 * sin θ ^ 2)

/-- **The forcing of the variation before the cut** (proof of Lemma 16.2.1):
`(∂_θ Y₁)' = k ∂_θ Y₁ + (R − e^{-kx} ṗ/2)/s²`. -/
theorem hasDerivAt_dYA1_R (hL : 0 < L) (hLπ : L ≤ π) {θ : ℝ} (hθ : θ ∈ Ud L d) (x : ℝ) :
    HasDerivAt (dYA1 L d θ)
      (-cos θ / sin θ * dYA1 L d θ x +
        (RA L d θ x - exp (-(-cos θ / sin θ) * x) *
          (cos θ * uT L d θ + sin θ * deriv (uT L d) θ) / 2) / sin θ ^ 2) x := by
  have hs := (sin_pos_Ud hθ).ne'
  refine (hasDerivAt_dYA1_x hL hLπ hθ x).congr_deriv ?_
  have hf := dXA_formula hL hLπ hθ x
  simp only [RA]
  generalize exp (-(-cos θ / sin θ) * x) = E at hf ⊢
  generalize jA L d θ x = J at hf ⊢
  have hd : dXA L d θ x = (-cos θ * XA L d θ x + E * (cos θ * uT L d θ +
      sin θ * deriv (uT L d) θ) - J / sin θ ^ 2) / sin θ := by
    rw [← hf]; field_simp
  rw [hd]
  field_simp
  ring

theorem continuous_RA {θ : ℝ} (hs : sin θ ≠ 0) : Continuous (RA L d θ) := by
  unfold RA
  have h1 : Continuous (YA1 L d θ) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_YA1_x (L := L) (d := d) hs x).continuousAt
  have h2 := continuous_XA (L := L) (d := d) hs
  have h3 := continuous_jA (L := L) (d := d) hs
  fun_prop

/-- **`R ≥ Y − a` before the cut** (proof of Lemma 16.2.1): by (16.13),
`a X − r² j/2 ≤ a X − (X − u)²/4 ≤ a(u + a) ≤ a/2`, using `u ≤ X` and `u + a < 1/2`. -/
theorem R_ge {θ : ℝ} (hs : 0 < sin θ) (ha0 : 0 ≤ -cos θ) {x : ℝ} (hx : 0 ≤ x)
    (hu0 : 0 ≤ uT L d θ) (huX : uT L d θ ≤ XA L d θ x) (hua : uT L d θ + -cos θ < 1 / 2) :
    YA1 L d θ x - -cos θ ≤ RA L d θ x := by
  have hk : 0 ≤ -cos θ / sin θ := div_nonneg ha0 hs.le
  have hc := cheb_XA (L := L) (d := d) hs hk hx
  have := R_alg ha0 hu0 huX hua hc
  unfold RA
  have e : jA L d θ x / (2 * sin θ ^ 2) = jA L d θ x / sin θ ^ 2 / 2 := by
    field_simp
  rw [e]
  linarith

end AngledSofa.Paper.L1621G
