import SofaProof.Theta3.Speed

/-!
# Lemma 15.3.2, analytic part: the trial area `A₃` and the marginal area `m`

Section 15.3.1 of the paper expresses the three-phase area through the matched speed and
regards the trial area as a function of the excess time. Notation: `𝖺 = −cos θ`, `s = sin θ`,
`b = 𝖺 + 1/2` (`bb`), `d = 𝖺 − 1/2` (`dd`), `Q(z) = b − d z²` (`Q3`), `J₃(u) = ∫₁ᵘ dz/Q`
(`J3`), and `H₃(θ, u) = φ(θ, u) + s J₃(u) − θ/2` (`H3`), all from `Theta3/Speed.lean`.

* `Wsp`: `W(u) = √(u² + 𝖺/(1 − 𝖺))` (proof of Theorem 13.6.1(a)).
* `A3`: the trial area (15.22), `A₃(θ, u) = sW(u)/3 + θ/4 + (s/2) ∫₁ᵘ z²/Q(z) dz`.
* `mslope`: the marginal area (15.23), `m(u) = 1/6 + (2/3) s² W(u)²` (`= 2ρ(u)²/3`).
* `trialSwitch_eq_phiA`: the trial switch in closed form, `φ = 2 arctan (𝖺/(s(W + u)))`;
  `hasDerivAt_H3_u`, `hasDerivAt_A3`: the partial derivatives in `u`.
* `dA3_eq`: (15.23), `∂ᵤA₃ = m(u) ∂ᵤH₃`; `dH3_pos`: `∂ᵤH₃ > 0` (as in (15.13)).
* `integrate_mslope`: the integration of (15.23) used in the proof of Lemma 15.3.2: for
  `1 < v < w` with `Q(w) > 0`, `m(v) ΔH₃ < ΔA₃ < m(w) ΔH₃`.
* `integral_sq_div_Q3`: `∫₁ᵘ z²/Q = (b J₃(u) − (u − 1))/d` for `d ≠ 0`.
* `G3_eq_A3`: (15.22) at the match, `G₃(θ) = A₃(θ, U(θ))` with `U = Uspeed`, for obtuse
  `θ ≠ 2π/3` (`d ≠ 0`). The paper also covers `d = 0` by the limit; Lemma 15.3.2 needs only
  `θ₊`, where `d = √3 − 3/2 ≠ 0`.
-/

noncomputable section
namespace AngledSofa.Paper.L1532
open Real Set ThreePhaseMatch Theta3

/-- `W(u) = √(u² + 𝖺/(1 − 𝖺))` with `𝖺 = −cos θ` (proof of Theorem 13.6.1(a)). -/
def Wsp (θ u : ℝ) : ℝ := sqrt (u ^ 2 + -cos θ / (1 + cos θ))

/-- The tangent of half the trial switch, `𝖺/(s(W + u))`. -/
def kk (θ u : ℝ) : ℝ := -cos θ / (sin θ * (Wsp θ u + u))

/-- The trial switch in closed form, `φ(θ, u) = 2 arctan (𝖺/(s(W + u)))`. -/
def phiA (θ u : ℝ) : ℝ := 2 * arctan (kk θ u)

section Obtuse
variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma Wsp_arg_nonneg (u : ℝ) : 0 ≤ u ^ 2 + -cos θ / (1 + cos θ) := by
  have hc := cos_neg' hθ1 hθ2
  have h1 := one_add_cos_pos hθ1 hθ2
  have : 0 ≤ -cos θ / (1 + cos θ) := div_nonneg (by linarith) h1.le
  positivity

lemma Wsp_sq (u : ℝ) : Wsp θ u ^ 2 = u ^ 2 + -cos θ / (1 + cos θ) :=
  sq_sqrt (Wsp_arg_nonneg hθ1 hθ2 u)

lemma sin_sq_mul_Wsp_sq (u : ℝ) :
    sin θ ^ 2 * Wsp θ u ^ 2 = sin θ ^ 2 * u ^ 2 - cos θ * (1 - cos θ) := by
  have h1 := one_add_cos_pos hθ1 hθ2
  rw [Wsp_sq hθ1 hθ2, sin_sq]
  field_simp
  ring

lemma abs_le_Wsp (u : ℝ) : |u| ≤ Wsp θ u := by
  rw [Wsp, ← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  have hc := cos_neg' hθ1 hθ2
  have h1 := one_add_cos_pos hθ1 hθ2
  have : 0 ≤ -cos θ / (1 + cos θ) := div_nonneg (by linarith) h1.le
  linarith

lemma Wsp_pos {u : ℝ} (hu : 0 < u) : 0 < Wsp θ u := by
  have := abs_le_Wsp hθ1 hθ2 u
  rw [abs_of_pos hu] at this; linarith

lemma neg_cos_le_sin_mul_Wsp (u : ℝ) : -cos θ ≤ sin θ * Wsp θ u := by
  have hs := sin_pos' hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  have hW : 0 ≤ Wsp θ u := sqrt_nonneg _
  have h2 := sin_sq_mul_Wsp_sq hθ1 hθ2 u
  have h3 := sin_sq_add_cos_sq θ
  have hcl := neg_one_le_cos θ
  nlinarith [sq_nonneg (sin θ * Wsp θ u), sq_nonneg u, mul_nonneg hs.le hW]

lemma kk_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ kk θ u := by
  have hs := sin_pos' hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  have hW : 0 ≤ Wsp θ u := sqrt_nonneg _
  unfold kk
  exact div_nonneg (by linarith) (by positivity)

lemma kk_le_one {u : ℝ} (hu : 0 < u) : kk θ u ≤ 1 := by
  have hs := sin_pos' hθ1 hθ2
  have hW := Wsp_pos hθ1 hθ2 hu
  have := neg_cos_le_sin_mul_Wsp hθ1 hθ2 u
  unfold kk
  rw [div_le_one (by positivity)]
  nlinarith

lemma Fu_phiA {u : ℝ} (hu : 0 < u) : Fu u θ (phiA θ u) = 0 := by
  have hs := sin_pos' hθ1 hθ2
  have hW := Wsp_pos hθ1 hθ2 hu
  have h1 := one_add_cos_pos hθ1 hθ2
  have hWs := Wsp_sq hθ1 hθ2 u
  have hsc := sin_sq_add_cos_sq θ
  set k := kk θ u with hk
  have hc2 : cos (phiA θ u) = (1 - k ^ 2) / (1 + k ^ 2) := by
    rw [phiA, cos_two_mul, cos_arctan, div_pow, sq_sqrt (by positivity)]
    field_simp; ring
  have hs2 : sin (phiA θ u) = 2 * k / (1 + k ^ 2) := by
    rw [phiA, sin_two_mul, cos_arctan, sin_arctan]
    have hq := sq_sqrt (show (0 : ℝ) ≤ 1 + k ^ 2 by positivity)
    have hq0 : 0 < √(1 + k ^ 2) := sqrt_pos.2 (by positivity)
    rw [← hk]
    generalize √(1 + k ^ 2) = q at hq hq0 ⊢
    rw [← hq]
    field_simp
  unfold Fu bb
  rw [hc2, hs2, hk, kk]
  field_simp
  have hE : (1 + cos θ) * Wsp θ u ^ 2 = (1 + cos θ) * u ^ 2 - cos θ := by
    rw [hWs]; field_simp; ring
  linear_combination (-2 * cos θ * (1 - cos θ)) * hE +
    (-2 * cos θ * (Wsp θ u ^ 2 - u ^ 2)) * hsc


lemma phiA_mem {u : ℝ} (hu : 0 < u) : phiA θ u ∈ Icc 0 (π / 2) := by
  have h0 := kk_nonneg hθ1 hθ2 hu.le
  have h1 := kk_le_one hθ1 hθ2 hu
  have a0 : 0 ≤ arctan (kk θ u) := arctan_nonneg.2 h0
  have a1 : arctan (kk θ u) ≤ π / 4 := by
    rw [← arctan_one]; exact arctan_strictMono.monotone h1
  unfold phiA
  constructor <;> linarith

/-- The trial switch in closed form: `φ(θ, u) = 2 arctan (𝖺/(s(W + u)))` (proof of
Theorem 13.6.1(a)). -/
lemma trialSwitch_eq_phiA {u : ℝ} (hu : 1 ≤ u) : trialSwitch θ u = phiA θ u := by
  have hs := sin_pos' hθ1 hθ2
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 hu
  exact (Fu_strictAntiOn hs (bb_pos hθ1 hθ2) (by linarith)).injOn
    ⟨ht.1.le, by linarith [ht.2]⟩ (phiA_mem hθ1 hθ2 (by linarith))
    (hF.trans (Fu_phiA hθ1 hθ2 (by linarith)).symm)

lemma hasDerivAt_Wsp {u : ℝ} (hu : 0 < u) : HasDerivAt (Wsp θ) (u / Wsp θ u) u := by
  have hW := Wsp_pos hθ1 hθ2 hu
  have h := ((hasDerivAt_pow 2 u).add_const (-cos θ / (1 + cos θ))).sqrt
    (by rw [← Wsp_sq hθ1 hθ2]; positivity)
  refine h.congr_deriv ?_
  change _ / (2 * Wsp θ u) = _
  field_simp
  push_cast
  ring

/-- `φ_u`, the derivative of the trial switch in the trial speed. -/
def phiU (θ u : ℝ) : ℝ :=
  2 * (1 / (1 + kk θ u ^ 2) *
    (cos θ * (sin θ * (u / Wsp θ u + 1)) / (sin θ * (Wsp θ u + u)) ^ 2))

lemma hasDerivAt_phiA {u : ℝ} (hu : 0 < u) : HasDerivAt (phiA θ) (phiU θ u) u := by
  have hs := sin_pos' hθ1 hθ2
  have hW := Wsp_pos hθ1 hθ2 hu
  have hd : HasDerivAt (fun x => sin θ * (Wsp θ x + x)) (sin θ * (u / Wsp θ u + 1)) u :=
    ((hasDerivAt_Wsp hθ1 hθ2 hu).add (hasDerivAt_id u)).const_mul _
  have hk : HasDerivAt (kk θ) (cos θ * (sin θ * (u / Wsp θ u + 1)) / (sin θ * (Wsp θ u + u)) ^ 2) u := by
    have := (hasDerivAt_const u (-cos θ)).div hd (by positivity)
    refine this.congr_deriv ?_
    ring
  exact (hk.arctan.const_mul 2)


end Obtuse

lemma continuous_Q3 (θ : ℝ) : Continuous (Q3 θ) := by unfold Q3; fun_prop

/-- The fundamental theorem of calculus for `∫₁ˣ p/Q`, where `Q > 0` on `[1, u]`. -/
lemma hasDerivAt_integral_div_Q3 {θ u : ℝ} {p : ℝ → ℝ} (hp : Continuous p) (hu : 1 ≤ u)
    (hQ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z) :
    HasDerivAt (fun x => ∫ z in (1 : ℝ)..x, p z / Q3 θ z) (p u / Q3 θ u) u := by
  have hopen : IsOpen {z | Q3 θ z ≠ 0} := isOpen_ne_fun (continuous_Q3 θ) continuous_const
  have hcont : ContinuousOn (fun z => p z / Q3 θ z) {z | Q3 θ z ≠ 0} :=
    hp.continuousOn.div (continuous_Q3 θ).continuousOn fun z hz => hz
  have hQu : Q3 θ u ≠ 0 := (hQ u ⟨hu, le_rfl⟩).ne'
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact hcont.mono fun z hz => (hQ z hz).ne'
  · exact hcont.stronglyMeasurableAtFilter hopen u hQu
  · exact hcont.continuousAt (hopen.mem_nhds hQu)

lemma hasDerivAt_J3 {θ u : ℝ} (hu : 1 ≤ u) (hQ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z) :
    HasDerivAt (J3 θ) (1 / Q3 θ u) u :=
  hasDerivAt_integral_div_Q3 (p := fun _ => 1) continuous_const hu hQ


/-- The trial area (15.22): `A₃(θ, u) = sW(u)/3 + θ/4 + (s/2) ∫₁ᵘ z²/Q(z) dz`. -/
def A3 (θ u : ℝ) : ℝ := sin θ * Wsp θ u / 3 + θ / 4 + sin θ / 2 * ∫ z in (1 : ℝ)..u, z ^ 2 / Q3 θ z

/-- The marginal area (15.23): `m(u) = 2ρ(u)²/3 = 1/6 + (2/3) s² W(u)²`. -/
def mslope (θ u : ℝ) : ℝ := 1 / 6 + 2 / 3 * sin θ ^ 2 * Wsp θ u ^ 2

section Obtuse
variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

lemma hasDerivAt_A3 {u : ℝ} (hu : 1 ≤ u) (hQ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z) :
    HasDerivAt (A3 θ) (sin θ * (u / Wsp θ u) / 3 + sin θ / 2 * (u ^ 2 / Q3 θ u)) u := by
  have h1 := ((hasDerivAt_Wsp hθ1 hθ2 (by linarith : (0:ℝ) < u)).const_mul (sin θ)).div_const 3
  have h2 := (hasDerivAt_integral_div_Q3 (p := fun z => z ^ 2) (continuous_pow 2) hu hQ).const_mul
    (sin θ / 2)
  exact (h1.add_const (θ / 4)).add h2

lemma hasDerivAt_H3_u {u : ℝ} (hu : 1 < u) (hQ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z) :
    HasDerivAt (H3 θ) (phiU θ u + sin θ * (1 / Q3 θ u)) u := by
  have h := (((hasDerivAt_phiA hθ1 hθ2 (by linarith : (0:ℝ) < u)).add
    ((hasDerivAt_J3 hu.le hQ).const_mul (sin θ))).sub_const (θ / 2))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hu] with x hx
  simp only [H3, trialSwitch_eq_phiA hθ1 hθ2 hx.le, Pi.add_apply]

/-- **(15.23)**: `∂ᵤA₃ = m(u) ∂ᵤH₃`. -/
lemma dA3_eq {u : ℝ} (hu : 0 < u) (hQ : 0 < Q3 θ u) :
    sin θ * (u / Wsp θ u) / 3 + sin θ / 2 * (u ^ 2 / Q3 θ u) =
      mslope θ u * (phiU θ u + sin θ * (1 / Q3 θ u)) := by
  have hs := sin_pos' hθ1 hθ2
  have hW := Wsp_pos hθ1 hθ2 hu
  have h1 := one_add_cos_pos hθ1 hθ2
  have hWs := Wsp_sq hθ1 hθ2 u
  have hsc := sin_sq_add_cos_sq θ
  have hK : (1 + cos θ) * (-cos θ / (1 + cos θ)) = -cos θ := by field_simp
  unfold mslope phiU kk
  have hQd : Q3 θ u = 1 / 2 - cos θ + (cos θ + 1 / 2) * u ^ 2 := by unfold Q3 bb dd; ring
  generalize Wsp θ u = W at *
  generalize Q3 θ u = Q at *
  generalize -cos θ / (1 + cos θ) = K at *
  generalize cos θ = c at *
  generalize sin θ = s at *
  field_simp
  linear_combination
    (12*(-4*W^3*c*s^2 - 4*W^2*c*s^2*u + W^2*s^2*u - W*c + 2*W*s^2*u^2 + c^2*u - c*u + s^2*u^3)) * hQd +
    (-6*s^2*(4*K*W*s^2 + 8*K*s^2*u + 4*W^3*s^2 + 8*W^2*s^2*u + 8*W*c^2*u^2 - 4*W*c^2 + 4*W*c*u^2 + 4*W*c + 8*W*s^2*u^2 - 3*W*u^2 + W + 8*c^2*u^3 - 8*c^2*u + 2*c*u^3 + 6*c*u + 8*s^2*u^3 - 7*u^3 + u)) * hWs +
    (-6*(-4*K^2*W*c^2 + 4*K^2*W*s^2 + 4*K^2*W - 8*K^2*c^2*u + 8*K^2*s^2*u + 8*K^2*u - 4*K*W*c^2*u^2 - 4*K*W*c^2 + 4*K*W*c*u^2 + 4*K*W*c + 12*K*W*s^2*u^2 + 9*K*W*u^2 + K*W - 8*K*c^2*u^3 - 8*K*c^2*u + 2*K*c*u^3 + 6*K*c*u + 16*K*s^2*u^3 + 9*K*u^3 + K*u - 4*W*c^2*u^2 + 8*W*c*u^2 + 8*W*s^2*u^4 - 8*c^2*u^3 + 8*c*u^3 + 8*s^2*u^5)) * hsc +
    (-6*(c - 1)*(4*K*W*c^2 - 4*K*W + 8*K*c^2*u - 8*K*u + 4*W*c^2*u^2 - 4*W*c*u^2 - 9*W*u^2 - W + 8*c^2*u^3 - 2*c*u^3 + 2*c*u - 9*u^3 - u)) * hK


omit hθ1 hθ2 in
lemma mslope_pos (u : ℝ) : 0 < mslope θ u := by unfold mslope; positivity

lemma mslope_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : mslope θ x < mslope θ y := by
  have hs := sin_pos' hθ1 hθ2
  unfold mslope
  rw [Wsp_sq hθ1 hθ2, Wsp_sq hθ1 hθ2]
  have : x ^ 2 < y ^ 2 := by nlinarith
  have : 0 < sin θ ^ 2 := by positivity
  nlinarith

lemma dH3_pos {u : ℝ} (hu : 0 < u) (hQ : 0 < Q3 θ u) : 0 < phiU θ u + sin θ * (1 / Q3 θ u) := by
  have hs := sin_pos' hθ1 hθ2
  have hW := Wsp_pos hθ1 hθ2 hu
  have hA : 0 < sin θ * (u / Wsp θ u) / 3 + sin θ / 2 * (u ^ 2 / Q3 θ u) := by positivity
  rw [dA3_eq hθ1 hθ2 hu hQ] at hA
  exact pos_of_mul_pos_right hA (mslope_pos u).le

/-- **Integration of (15.23) over the missing time**: for `1 < v < w` with `Q(w) > 0`, the area
gained between the trial speeds `v` and `w` lies strictly between `m(v)` and `m(w)` times the
excess time gained. -/
theorem integrate_mslope {v w : ℝ} (hv : 1 < v) (hvw : v < w) (hQ : 0 < Q3 θ w) :
    mslope θ v * (H3 θ w - H3 θ v) < A3 θ w - A3 θ v ∧
      A3 θ w - A3 θ v < mslope θ w * (H3 θ w - H3 θ v) := by
  have hb := bb_pos hθ1 hθ2
  have hQx : ∀ x ∈ Icc v w, ∀ z ∈ Icc 1 x, 0 < Q3 θ z := fun x hx z hz =>
    Q3_pos_of_le hQ hz.1 (hz.2.trans hx.2) hb
  have hdA : ∀ x ∈ Icc v w, HasDerivAt (A3 θ)
      (sin θ * (x / Wsp θ x) / 3 + sin θ / 2 * (x ^ 2 / Q3 θ x)) x := fun x hx =>
    hasDerivAt_A3 hθ1 hθ2 (by linarith [hx.1]) (hQx x hx)
  have hdH : ∀ x ∈ Icc v w, HasDerivAt (H3 θ) (phiU θ x + sin θ * (1 / Q3 θ x)) x :=
    fun x hx => hasDerivAt_H3_u hθ1 hθ2 (by linarith [hx.1]) (hQx x hx)
  have hQ' : ∀ x ∈ Icc v w, 0 < Q3 θ x := fun x hx => hQx x hx x ⟨by linarith [hx.1], le_rfl⟩
  have key : ∀ M : ℝ, ∀ x ∈ Icc v w, HasDerivAt (fun y => A3 θ y - M * H3 θ y)
      ((mslope θ x - M) * (phiU θ x + sin θ * (1 / Q3 θ x))) x := by
    intro M x hx
    refine ((hdA x hx).sub ((hdH x hx).const_mul M)).congr_deriv ?_
    rw [dA3_eq hθ1 hθ2 (by linarith [hx.1]) (hQ' x hx)]
    ring
  have hcont : ∀ M : ℝ, ContinuousOn (fun y => A3 θ y - M * H3 θ y) (Icc v w) :=
    fun M x hx => (key M x hx).continuousAt.continuousWithinAt
  have hint : ∀ x ∈ interior (Icc v w), x ∈ Icc v w ∧ v < x ∧ x < w := by
    intro x hx
    rw [interior_Icc] at hx
    exact ⟨Ioo_subset_Icc_self hx, hx.1, hx.2⟩
  have h1 : StrictMonoOn (fun y => A3 θ y - mslope θ v * H3 θ y) (Icc v w) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc v w) (hcont _) fun x hx => ?_
    obtain ⟨hx, hvx, -⟩ := hint x hx
    rw [(key _ x hx).deriv]
    exact mul_pos (by linarith [mslope_lt hθ1 hθ2 (by linarith) hvx])
      (dH3_pos hθ1 hθ2 (by linarith) (hQ' x hx))
  have h2 : StrictAntiOn (fun y => A3 θ y - mslope θ w * H3 θ y) (Icc v w) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc v w) (hcont _) fun x hx => ?_
    obtain ⟨hx, hvx, hxw⟩ := hint x hx
    rw [(key _ x hx).deriv]
    exact mul_neg_of_neg_of_pos (by linarith [mslope_lt hθ1 hθ2 (by linarith) hxw])
      (dH3_pos hθ1 hθ2 (by linarith) (hQ' x hx))
  have hvm : v ∈ Icc v w := ⟨le_rfl, hvw.le⟩
  have hwm : w ∈ Icc v w := ⟨hvw.le, le_rfl⟩
  have e1 := h1 hvm hwm hvw
  have e2 := h2 hvm hwm hvw
  simp only at e1 e2
  constructor <;> linarith

end Obtuse

section Obtuse
variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

omit hθ1 hθ2 in
/-- `∫₁ᵘ z²/Q = (b J₃(u) − (u − 1))/d`, the evaluation below (15.22). -/
lemma integral_sq_div_Q3 {u : ℝ} (hu : 1 ≤ u) (hQ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z) (hd : dd θ ≠ 0) :
    ∫ z in (1 : ℝ)..u, z ^ 2 / Q3 θ z = (bb θ * J3 θ u - (u - 1)) / dd θ := by
  have he : ∀ z ∈ uIcc 1 u, z ^ 2 / Q3 θ z = (bb θ * (1 / Q3 θ z) - 1) / dd θ := by
    intro z hz
    rw [uIcc_of_le hu] at hz
    have hQz := (hQ z hz).ne'
    have hb : bb θ = Q3 θ z + dd θ * z ^ 2 := by unfold Q3; ring
    rw [hb]
    field_simp
    ring
  have hi : IntervalIntegrable (fun z => 1 / Q3 θ z) MeasureTheory.volume 1 u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact continuousOn_const.div (continuous_Q3 θ).continuousOn fun z hz => (hQ z hz).ne'
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hi.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp [J3]

/-- `W(U) = λ` at the match (proof of Theorem 13.6.1(a)). -/
lemma Wsp_Uspeed : Wsp θ (Uspeed θ) = lam3 θ (threePhaseAngle θ) := by
  have hs := sin_pos' hθ1 hθ2
  have h1 := one_add_cos_pos hθ1 hθ2
  have hc := cos_neg' hθ1 hθ2
  have hp := lam_mul_pos hθ1 hθ2
  have hl : 0 < lam3 θ (threePhaseAngle θ) := pos_of_mul_pos_left hp (by positivity)
  have hsq := sq_lam_mul hθ1 hθ2
  have hsc := sin_sq_add_cos_sq θ
  rw [Wsp, ← sqrt_sq hl.le]
  congr 1
  have hs2 : sin θ ^ 2 ≠ 0 := by positivity
  have h4 : (lam3 θ (threePhaseAngle θ) ^ 2 - Uspeed θ ^ 2) * sin θ ^ 2 = cos θ ^ 2 - cos θ := by
    apply mul_right_cancel₀ hs2; linear_combination hsq
  have h5 : lam3 θ (threePhaseAngle θ) ^ 2 = Uspeed θ ^ 2 + (cos θ ^ 2 - cos θ) / sin θ ^ 2 := by
    field_simp; linear_combination h4
  have e : sin θ ^ 2 = (1 - cos θ) * (1 + cos θ) := by linear_combination hsc
  have h1c : (1 - cos θ) ≠ 0 := by linarith
  rw [h5, e]
  field_simp
  ring
end Obtuse

set_option maxHeartbeats 4000000 in
/-- **(15.22) at the match**: `G₃(θ) = A₃(θ, U(θ))`, for `θ ≠ 2π/3` (`d ≠ 0`). The hyperbolic
functions of the middle phase are eliminated by the matching equation, `J₃(U) = h/s` and
`W(U) = λ`. -/
theorem G3_eq_A3 {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hd : dd θ ≠ 0) :
    G3 θ = A3 θ (Uspeed θ) := by
  have hint := integral_sq_div_Q3 (one_lt_Uspeed hθ1 hθ2).le
    (fun z hz => Q3_pos_of_le (Q3_Uspeed_pos hθ1 hθ2) hz.1 hz.2 (bb_pos hθ1 hθ2)) hd
  have hW := Wsp_Uspeed hθ1 hθ2
  have hk : kappa3Sq θ ≠ 0 := by
    have hs := sin_pos' hθ1 hθ2
    have hc := cos_neg' hθ1 hθ2
    unfold kappa3Sq
    refine div_ne_zero ?_ (by positivity)
    unfold dd at hd
    intro h
    have : (2 * cos θ - 1) * (2 * cos θ + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact hd (by linarith)
  have hk1 : kappa3Sq θ + 1 ≠ 0 := by
    have := neg_one_lt_kappa3Sq θ (sin_pos' hθ1 hθ2).ne'
    intro h; linarith
  have hs := sin_pos' hθ1 hθ2
  have hc0 := cos_neg' hθ1 hθ2
  have h1c := one_add_cos_pos hθ1 hθ2
  obtain ⟨⟨h0, hh⟩, hz⟩ := (spec_iff hθ1 hθ2).1 (threePhaseAngle_spec hθ1 hθ2)
  have hJ : sin θ * J3 θ (Uspeed θ) = θ / 2 - threePhaseAngle θ := by
    rw [Uspeed_eq_Zm hθ1 hθ2]
    exact J3_Zm hθ1 hθ2 ⟨by linarith, by linarith⟩
  have hJ' : J3 θ (Uspeed θ) = (θ / 2 - threePhaseAngle θ) / sin θ := by
    field_simp; linarith
  unfold A3
  rw [hint, hW, hJ', G3_eq_Rc hθ1 hθ2 hk hk1]
  set t := threePhaseAngle θ with ht
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hg := gI_lam3 hst.ne' hs.ne' h1c.ne' (tan_half_mul' hθ1 hθ2)
  have hτ : tan (θ / 2) = sin θ / (1 + cos θ) := by
    have := tan_half_mul' hθ1 hθ2; field_simp; linarith
  have e1 : θ - t - θ / 2 = θ / 2 - t := by ring
  have e2 : t - θ / 2 = -(θ / 2 - t) := by ring
  have hC2 := kSq_mul_C₂ θ (θ / 2 - t)
  simp only [Rc, pcoef, Ecoef, Dcoef, P2c, hc]
  rw [e1, e2, C₀_neg', S₁_neg', cos_sub, sin_sub, ← ht]
  unfold Pm Dm at hz
  generalize gI θ (lam3 θ t) t = γ at hg ⊢
  unfold Uspeed lam3
  rw [hτ] at hg ⊢
  have hC : 0 < C₀ θ (θ / 2 - t) := C₀_pos_of_lt hθ1 hθ2 (by linarith) (by linarith)
  generalize C₀ θ (θ / 2 - t) = C at hC hC2 hz ⊢
  generalize S₁ θ (θ / 2 - t) = S at hz ⊢
  generalize C₂ θ (θ / 2 - t) = C2 at hC2 ⊢
  have huv := sin_sq_add_cos_sq t
  have hsc := sin_sq_add_cos_sq θ
  unfold kappa3Sq at hk hk1 hC2 ⊢
  unfold K₀ bb at *
  unfold dd at *
  generalize cos t = u at hg hz huv ⊢
  generalize hv : sin t = v at hg hz hst huv ⊢
  generalize cos θ = c at *
  generalize sin θ = s at *
  have hκ : 4 * c ^ 2 - 1 ≠ 0 := by
    intro h; apply hk; rw [h]; simp
  have hγ : γ = s / (1 + c) + ((1 / 2 - c) * u - 1 / 2 - s * v) / v := by
    rw [← hg]; field_simp; ring
  have hC2' : C2 = (C - 1) * (4 * s ^ 2) / (4 * c ^ 2 - 1) := by
    field_simp at hC2 ⊢; linarith
  have hden : s * v - (-c - 1 / 2) * ((1 / 2 - c) * u - 1 / 2 - s * v) ≠ 0 := by
    intro h0
    have h1 : ((1 / 2 - c) * u - 1 / 2 - s * v) * s * C = 0 := by linear_combination hz + S * h0
    have h2 : (1 / 2 - c) * u - 1 / 2 - s * v = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · linarith
      · linarith
    rw [h2] at h0
    have : 0 < s * v := mul_pos hs hst
    linarith
  have hS : S = ((1 / 2 - c) * u - 1 / 2 - s * v) * s * C /
      (s * v - (-c - 1 / 2) * ((1 / 2 - c) * u - 1 / 2 - s * v)) := by
    rw [eq_div_iff hden]; linear_combination -hz
  subst hγ hC2' hS
  have hc12 : c - 1 / 2 ≠ 0 := by intro h; linarith
  have hk3 : (4 * c ^ 2 - 1) / (4 * s ^ 2) + 1 = 3 / (4 * s ^ 2) := by
    field_simp; linarith
  rw [hk3]
  generalize hDn : s * v - (-c - 1 / 2) * ((1 / 2 - c) * u - 1 / 2 - s * v) = Dn at hden ⊢
  generalize hK4 : 4 * c ^ 2 - 1 = K4 at hκ ⊢
  generalize ha1 : 1 + c = a1 at h1c ⊢
  generalize hcm : c - 1 / 2 = cm at hc12 ⊢
  generalize hdm : -c - 1 / 2 = dm at hd ⊢
  have hC0 := hC.ne'
  have hv0 := hst.ne'
  have hs0 := hs.ne'
  have ha0 := h1c.ne'
  field_simp
  linear_combination
    (16*C*K4^2*a1*c^2*dm*s^2*u^2 + 32*C*K4^2*a1*c*dm*s^3*u*v - 24*C*K4^2*a1*c*dm*s^2*u^2 + 8*C*K4^2*a1*c*dm*s^2*u + 16*C*K4^2*a1*dm*s^4*v^2 - 24*C*K4^2*a1*dm*s^3*u*v + 8*C*K4^2*a1*dm*s^3*v + 8*C*K4^2*a1*dm*s^2*u^2 - 8*C*K4^2*a1*dm*s^2*u - 32*C*K4^2*c*dm*s^3*u*v - 32*C*K4^2*dm*s^4*v^2 + 32*C*K4^2*dm*s^3*u*v - 64*C*K4*a1*c^4*dm*s*u*v - 64*C*K4*a1*c^3*dm*s^2*v^2 + 160*C*K4*a1*c^3*dm*s*u*v - 64*C*K4*a1*c^2*cm*dm*s^3*u*v + 96*C*K4*a1*c^2*dm*s^2*v^2 - 128*C*K4*a1*c^2*dm*s*u*v + 64*C*K4*a1*c*cm*dm*s^4*u^2 - 64*C*K4*a1*c*cm*dm*s^4*v^2 - 32*C*K4*a1*c*cm*dm*s^3*u*v - 32*C*K4*a1*c*cm*dm*s^3*v + 96*C*K4*a1*c*cm*dm*s^2*v^2 - 64*C*K4*a1*c*cm*dm*s^2 + 96*C*K4*a1*c*cm*s^2*t*v - 48*C*K4*a1*c*cm*s^2*θ*v + 96*C*K4*a1*c*cm*s^2*u - 32*C*K4*a1*c*dm*s^2*v^2 + 32*C*K4*a1*c*dm*s*u*v + 64*C*K4*a1*cm*dm*s^5*u*v - 32*C*K4*a1*cm*dm*s^4*u^2 + 32*C*K4*a1*cm*dm*s^4*u - 64*C*K4*a1*cm*dm*s^4*v^2 - 64*C*K4*a1*cm*dm*s^3*u*v - 32*C*K4*a1*cm*dm*s^3*v + 96*C*K4*a1*cm*dm*s^2*t*v - 48*C*K4*a1*cm*dm*s^2*θ*v - 32*C*K4*a1*cm*dm*s^2*u + 32*C*K4*a1*cm*dm*s^2 + 96*C*K4*a1*cm*s^3*v - 48*C*K4*a1*cm*s^2*t*v + 24*C*K4*a1*cm*s^2*θ*v - 48*C*K4*a1*cm*s^2*u + 48*C*K4*a1*cm*s^2 + 128*C*K4*c*cm*dm*s^4*v^2 - 96*C*K4*c*cm*dm*s^2*v^2 - 128*C*K4*cm*dm*s^5*u*v + 128*C*K4*cm*dm*s^4*v^2 + 96*C*K4*cm*dm*s^3*u*v - 192*C*K4*cm*dm*s^2*t*v + 96*C*K4*cm*dm*s^2*θ*v - 96*C*K4*cm*dm*s^2*v^2 + 256*C*a1*c^4*cm*dm*s^2*v^2 - 192*C*a1*c^4*cm*dm*v^2 - 256*C*a1*c^3*cm*dm*s^3*u*v - 128*C*a1*c^3*cm*dm*s^2*v^2 + 192*C*a1*c^3*cm*dm*s*u*v - 384*C*a1*c^3*cm*dm*t*v + 192*C*a1*c^3*cm*dm*θ*v + 96*C*a1*c^3*cm*dm*v^2 + 384*C*a1*c^2*cm*dm*s^3*u*v - 256*C*a1*c^2*cm*dm*s^2*v^2 - 288*C*a1*c^2*cm*dm*s*u*v + 576*C*a1*c^2*cm*dm*t*v - 288*C*a1*c^2*cm*dm*θ*v + 192*C*a1*c^2*cm*dm*v^2 - 128*C*a1*c*cm*dm*s^3*u*v + 128*C*a1*c*cm*dm*s^2*v^2 + 96*C*a1*c*cm*dm*s*u*v - 192*C*a1*c*cm*dm*t*v + 96*C*a1*c*cm*dm*θ*v - 96*C*a1*c*cm*dm*v^2) * hDn +
    (-16*C*K4*a1*c^4*dm*s^2*u^3 - 16*C*K4*a1*c^3*cm*dm*s^2*u^3 - 32*C*K4*a1*c^3*dm*s^3*u^2*v + 24*C*K4*a1*c^3*dm*s^2*u^3 - 16*C*K4*a1*c^3*dm*s^2*u^2 - 48*C*K4*a1*c^2*cm*dm*s^3*u^2*v - 16*C*K4*a1*c^2*cm*dm*s^2*u^2 - 16*C*K4*a1*c^2*dm*s^4*u^3 - 16*C*K4*a1*c^2*dm*s^4*u*v^2 + 24*C*K4*a1*c^2*dm*s^3*u^2*v - 16*C*K4*a1*c^2*dm*s^3*u*v - 4*C*K4*a1*c^2*dm*s^2*u^3 + 16*C*K4*a1*c^2*dm*s^2*u^2 - 4*C*K4*a1*c^2*dm*s^2*u - 48*C*K4*a1*c*cm*dm*s^4*u*v^2 - 32*C*K4*a1*c*cm*dm*s^3*u*v + 12*C*K4*a1*c*cm*dm*s^2*u^3 - 8*C*K4*a1*c*cm*dm*s^2*u^2 - 4*C*K4*a1*c*cm*dm*s^2*u - 32*C*K4*a1*c*dm*s^5*u^2*v + 16*C*K4*a1*c*dm*s^4*u^3 - 16*C*K4*a1*c*dm*s^4*u^2 - 8*C*K4*a1*c*dm*s^4*u*v^2 + 8*C*K4*a1*c*dm*s^3*u^2*v - 8*C*K4*a1*c*dm*s^3*u*v - 6*C*K4*a1*c*dm*s^2*u^3 + 4*C*K4*a1*c*dm*s^2*u^2 + 2*C*K4*a1*c*dm*s^2*u - 16*C*K4*a1*cm*dm*s^5*v^3 - 16*C*K4*a1*cm*dm*s^4*v^2 + 12*C*K4*a1*cm*dm*s^3*u^2*v - 8*C*K4*a1*cm*dm*s^3*u*v - 4*C*K4*a1*cm*dm*s^3*v - 4*C*K4*a1*cm*dm*s^2*u^3 + 8*C*K4*a1*cm*dm*s^2*u^2 - 4*C*K4*a1*cm*dm*s^2*u - 16*C*K4*a1*dm*s^6*u*v^2 + 16*C*K4*a1*dm*s^5*u^2*v - 16*C*K4*a1*dm*s^5*u*v - 8*C*K4*a1*dm*s^5*v^3 - 4*C*K4*a1*dm*s^4*u^3 + 8*C*K4*a1*dm*s^4*u^2 + 8*C*K4*a1*dm*s^4*u*v^2 - 4*C*K4*a1*dm*s^4*u - 16*C*K4*a1*dm*s^4*v^2 - 6*C*K4*a1*dm*s^3*u^2*v + 12*C*K4*a1*dm*s^3*u*v - 6*C*K4*a1*dm*s^3*v + 2*C*K4*a1*dm*s^2*u^3 - 4*C*K4*a1*dm*s^2*u^2 + 2*C*K4*a1*dm*s^2*u + 32*C*K4*c^3*dm*s^3*u^2*v + 32*C*K4*c^2*cm*dm*s^3*u^2*v + 32*C*K4*c^2*dm*s^4*u*v^2 - 32*C*K4*c^2*dm*s^3*u^2*v + 16*C*K4*c^2*dm*s^3*u*v + 64*C*K4*c*cm*dm*s^4*u*v^2 + 16*C*K4*c*cm*dm*s^3*u^2*v + 16*C*K4*c*cm*dm*s^3*u*v + 32*C*K4*c*dm*s^5*u^2*v - 8*C*K4*c*dm*s^3*u^2*v - 8*C*K4*c*dm*s^3*u*v + 32*C*K4*cm*dm*s^5*v^3 + 16*C*K4*cm*dm*s^4*u*v^2 + 16*C*K4*cm*dm*s^4*v^2 - 16*C*K4*cm*dm*s^3*u^2*v + 16*C*K4*cm*dm*s^3*u*v + 32*C*K4*dm*s^6*u*v^2 - 16*C*K4*dm*s^5*u^2*v + 16*C*K4*dm*s^5*u*v + 16*C*K4*dm*s^5*v^3 - 8*C*K4*dm*s^4*u*v^2 + 24*C*K4*dm*s^4*v^2 + 8*C*K4*dm*s^3*u^2*v - 8*C*K4*dm*s^3*u*v - 64*C*a1*c^6*dm*s^2*u^3 + 64*C*a1*c^6*dm*s*u^2*v - 64*C*a1*c^5*cm*dm*s^2*u^3 + 64*C*a1*c^5*cm*dm*s*u^2*v - 128*C*a1*c^5*dm*s^3*u^2*v + 96*C*a1*c^5*dm*s^2*u^3 - 64*C*a1*c^5*dm*s^2*u^2 + 64*C*a1*c^5*dm*s^2*u*v^2 - 160*C*a1*c^5*dm*s*u^2*v + 32*C*a1*c^5*dm*s*u*v - 128*C*a1*c^4*cm*dm*s^3*u^2*v - 64*C*a1*c^4*cm*dm*s^2*u^2 + 128*C*a1*c^4*cm*dm*s^2*u*v^2 - 64*C*a1*c^4*cm*dm*s*u^2*v + 32*C*a1*c^4*cm*dm*s*u*v - 64*C*a1*c^4*dm*s^4*u^3 - 64*C*a1*c^4*dm*s^4*u*v^2 + 160*C*a1*c^4*dm*s^3*u^2*v - 64*C*a1*c^4*dm*s^3*u*v + 64*C*a1*c^4*dm*s^2*u^2 - 96*C*a1*c^4*dm*s^2*u*v^2 - 16*C*a1*c^4*dm*s^2*u + 112*C*a1*c^4*dm*s*u^2*v - 64*C*a1*c^4*dm*s*u*v - 64*C*a1*c^3*cm*dm*s^4*u^3 - 64*C*a1*c^3*cm*dm*s^4*u*v^2 + 32*C*a1*c^3*cm*dm*s^3*u^2*v - 64*C*a1*c^3*cm*dm*s^3*u*v + 64*C*a1*c^3*cm*dm*s^3*v^3 + 64*C*a1*c^3*cm*dm*s^2*u^3 - 32*C*a1*c^3*cm*dm*s^2*u^2 - 256*C*a1*c^3*cm*dm*s^2*u*v^2 + 48*C*a1*c^3*cm*dm*s^2*u + 32*C*a1*c^3*cm*dm*s^2*v^2 - 48*C*a1*c^3*cm*dm*s*u^2*v - 16*C*a1*c^3*cm*dm*s*u*v - 96*C*a1*c^3*cm*s^2*t*u*v + 48*C*a1*c^3*cm*s^2*θ*u*v - 96*C*a1*c^3*cm*s^2*u^2 - 128*C*a1*c^3*dm*s^5*u^2*v + 64*C*a1*c^3*dm*s^4*u^3 - 64*C*a1*c^3*dm*s^4*u^2 + 32*C*a1*c^3*dm*s^4*u*v^2 - 64*C*a1*c^3*dm*s^3*u^2*v + 32*C*a1*c^3*dm*s^3*v^3 - 48*C*a1*c^3*dm*s^2*u^3 + 32*C*a1*c^3*dm*s^2*u^2 + 16*C*a1*c^3*dm*s^2*u*v^2 + 8*C*a1*c^3*dm*s^2*u + 48*C*a1*c^3*dm*s^2*v^2 + 8*C*a1*c^3*dm*s*u^2*v + 24*C*a1*c^3*dm*s*u*v - 128*C*a1*c^2*cm*dm*s^5*u^2*v + 32*C*a1*c^2*cm*dm*s^4*u^3 - 64*C*a1*c^2*cm*dm*s^4*u^2 + 64*C*a1*c^2*cm*dm*s^4*u*v^2 + 144*C*a1*c^2*cm*dm*s^3*u^2*v + 32*C*a1*c^2*cm*dm*s^3*u*v - 192*C*a1*c^2*cm*dm*s^3*v^3 + 64*C*a1*c^2*cm*dm*s^3*v - 96*C*a1*c^2*cm*dm*s^2*t*u*v + 48*C*a1*c^2*cm*dm*s^2*θ*u*v - 16*C*a1*c^2*cm*dm*s^2*u^3 - 16*C*a1*c^2*cm*dm*s^2*u^2 + 16*C*a1*c^2*cm*dm*s^2*u*v^2 - 48*C*a1*c^2*cm*dm*s^2*u - 96*C*a1*c^2*cm*dm*s^2*v^2 + 32*C*a1*c^2*cm*dm*s^2 + 64*C*a1*c^2*cm*dm*s*u^2*v - 32*C*a1*c^2*cm*dm*s*u*v - 96*C*a1*c^2*cm*s^3*t*v^2 + 48*C*a1*c^2*cm*s^3*θ*v^2 - 192*C*a1*c^2*cm*s^3*u*v + 48*C*a1*c^2*cm*s^2*t*u*v - 48*C*a1*c^2*cm*s^2*t*v - 24*C*a1*c^2*cm*s^2*θ*u*v + 24*C*a1*c^2*cm*s^2*θ*v + 48*C*a1*c^2*cm*s^2*u^2 - 96*C*a1*c^2*cm*s^2*u - 64*C*a1*c^2*dm*s^6*u*v^2 + 64*C*a1*c^2*dm*s^5*u^2*v - 64*C*a1*c^2*dm*s^5*u*v - 32*C*a1*c^2*dm*s^5*v^3 + 32*C*a1*c^2*dm*s^4*u^2 - 48*C*a1*c^2*dm*s^4*u*v^2 - 16*C*a1*c^2*dm*s^4*u - 64*C*a1*c^2*dm*s^4*v^2 + 32*C*a1*c^2*dm*s^3*u^2*v + 16*C*a1*c^2*dm*s^3*u*v - 48*C*a1*c^2*dm*s^3*v^3 - 24*C*a1*c^2*dm*s^3*v + 12*C*a1*c^2*dm*s^2*u^3 - 32*C*a1*c^2*dm*s^2*u^2 + 24*C*a1*c^2*dm*s^2*u*v^2 + 12*C*a1*c^2*dm*s^2*u - 72*C*a1*c^2*dm*s^2*v^2 - 32*C*a1*c^2*dm*s*u^2*v + 16*C*a1*c^2*dm*s*u*v - 64*C*a1*c*cm*dm*s^6*u*v^2 + 64*C*a1*c*cm*dm*s^5*u^2*v - 64*C*a1*c*cm*dm*s^5*u*v + 32*C*a1*c*cm*dm*s^5*v^3 + 16*C*a1*c*cm*dm*s^4*u^3 + 80*C*a1*c*cm*dm*s^4*u*v^2 - 16*C*a1*c*cm*dm*s^4*u + 64*C*a1*c*cm*dm*s^4*v^2 - 96*C*a1*c*cm*dm*s^3*t*v^2 + 48*C*a1*c*cm*dm*s^3*θ*v^2 - 8*C*a1*c*cm*dm*s^3*u^2*v - 96*C*a1*c*cm*dm*s^3*u*v + 80*C*a1*c*cm*dm*s^3*v^3 - 40*C*a1*c*cm*dm*s^3*v - 48*C*a1*c*cm*dm*s^2*t*v + 24*C*a1*c*cm*dm*s^2*θ*v - 12*C*a1*c*cm*dm*s^2*u^3 + 104*C*a1*c*cm*dm*s^2*u^2 + 40*C*a1*c*cm*dm*s^2*u*v^2 - 92*C*a1*c*cm*dm*s^2*u - 8*C*a1*c*cm*dm*s^2*v^2 - 16*C*a1*c*cm*dm*s*u^2*v + 16*C*a1*c*cm*dm*s*u*v - 96*C*a1*c*cm*s^4*v^2 + 96*C*a1*c*cm*s^3*t*v^2 - 48*C*a1*c*cm*s^3*θ*v^2 + 96*C*a1*c*cm*s^3*u*v - 96*C*a1*c*cm*s^3*v + 24*C*a1*c*cm*s^2*t*u*v - 12*C*a1*c*cm*s^2*θ*u*v + 24*C*a1*c*cm*s^2*u^2 - 24*C*a1*c*cm*s^2 + 32*C*a1*c*dm*s^5*u^2*v - 16*C*a1*c*dm*s^4*u^3 + 16*C*a1*c*dm*s^4*u^2 + 40*C*a1*c*dm*s^4*u*v^2 - 24*C*a1*c*dm*s^3*u^2*v + 24*C*a1*c*dm*s^3*u*v + 16*C*a1*c*dm*s^3*v^3 + 6*C*a1*c*dm*s^2*u^3 - 4*C*a1*c*dm*s^2*u^2 - 8*C*a1*c*dm*s^2*u*v^2 - 2*C*a1*c*dm*s^2*u + 24*C*a1*c*dm*s^2*v^2 + 8*C*a1*c*dm*s*u^2*v - 8*C*a1*c*dm*s*u*v + 32*C*a1*cm*dm*s^6*u*v^2 - 16*C*a1*cm*dm*s^5*v^3 - 8*C*a1*cm*dm*s^4*u^3 + 16*C*a1*cm*dm*s^4*u^2 - 48*C*a1*cm*dm*s^4*u*v^2 - 8*C*a1*cm*dm*s^4*u - 80*C*a1*cm*dm*s^4*v^2 + 48*C*a1*cm*dm*s^3*t*v^2 - 24*C*a1*cm*dm*s^3*θ*v^2 - 28*C*a1*cm*dm*s^3*u^2*v + 96*C*a1*cm*dm*s^3*u*v - 68*C*a1*cm*dm*s^3*v + 24*C*a1*cm*dm*s^2*t*u*v - 24*C*a1*cm*dm*s^2*t*v - 12*C*a1*cm*dm*s^2*θ*u*v + 12*C*a1*cm*dm*s^2*θ*v + 4*C*a1*cm*dm*s^2*u^3 - 40*C*a1*cm*dm*s^2*u^2 + 68*C*a1*cm*dm*s^2*u - 32*C*a1*cm*dm*s^2 + 48*C*a1*cm*s^4*v^2 - 24*C*a1*cm*s^3*t*v^2 + 12*C*a1*cm*s^3*θ*v^2 - 12*C*a1*cm*s^2*t*u*v + 12*C*a1*cm*s^2*t*v + 6*C*a1*cm*s^2*θ*u*v - 6*C*a1*cm*s^2*θ*v - 12*C*a1*cm*s^2*u^2 + 24*C*a1*cm*s^2*u - 12*C*a1*cm*s^2 + 16*C*a1*dm*s^6*u*v^2 - 16*C*a1*dm*s^5*u^2*v + 16*C*a1*dm*s^5*u*v + 8*C*a1*dm*s^5*v^3 + 4*C*a1*dm*s^4*u^3 - 8*C*a1*dm*s^4*u^2 - 8*C*a1*dm*s^4*u*v^2 + 4*C*a1*dm*s^4*u + 16*C*a1*dm*s^4*v^2 + 6*C*a1*dm*s^3*u^2*v - 12*C*a1*dm*s^3*u*v + 6*C*a1*dm*s^3*v - 2*C*a1*dm*s^2*u^3 + 4*C*a1*dm*s^2*u^2 - 2*C*a1*dm*s^2*u + 128*C*c^5*dm*s^3*u^2*v + 128*C*c^4*cm*dm*s^3*u^2*v + 128*C*c^4*dm*s^4*u*v^2 - 128*C*c^4*dm*s^3*u^2*v + 64*C*c^4*dm*s^3*u*v + 128*C*c^3*cm*dm*s^4*u*v^2 + 64*C*c^3*cm*dm*s^3*u^2*v + 64*C*c^3*cm*dm*s^3*u*v + 96*C*c^3*cm*dm*s^2*u*v^2 + 128*C*c^3*dm*s^5*u^2*v - 64*C*c^3*dm*s^3*u^2*v - 32*C*c^3*dm*s^3*u*v + 128*C*c^2*cm*dm*s^5*u^2*v - 64*C*c^2*cm*dm*s^4*u*v^2 - 192*C*c^2*cm*dm*s^3*u^2*v + 64*C*c^2*cm*dm*s^3*u*v + 96*C*c^2*cm*dm*s^3*v^3 + 192*C*c^2*cm*dm*s^2*t*u*v - 96*C*c^2*cm*dm*s^2*θ*u*v + 96*C*c^2*cm*dm*s^2*u*v^2 + 48*C*c^2*cm*dm*s^2*v^2 + 128*C*c^2*dm*s^6*u*v^2 - 64*C*c^2*dm*s^5*u^2*v + 64*C*c^2*dm*s^5*u*v + 64*C*c^2*dm*s^5*v^3 - 64*C*c^2*dm*s^4*u*v^2 + 96*C*c^2*dm*s^4*v^2 + 64*C*c^2*dm*s^3*u^2*v - 48*C*c^2*dm*s^3*u*v + 128*C*c*cm*dm*s^6*u*v^2 + 64*C*c*cm*dm*s^5*u*v - 64*C*c*cm*dm*s^5*v^3 - 128*C*c*cm*dm*s^4*u*v^2 - 96*C*c*cm*dm*s^4*v^2 + 192*C*c*cm*dm*s^3*t*v^2 - 96*C*c*cm*dm*s^3*θ*v^2 - 16*C*c*cm*dm*s^3*u^2*v + 128*C*c*cm*dm*s^3*u*v + 48*C*c*cm*dm*s^3*v^3 + 96*C*c*cm*dm*s^2*t*v - 48*C*c*cm*dm*s^2*θ*v - 24*C*c*cm*dm*s^2*u*v^2 + 72*C*c*cm*dm*s^2*v^2 - 32*C*c*dm*s^5*u^2*v + 8*C*c*dm*s^3*u^2*v + 8*C*c*dm*s^3*u*v - 64*C*cm*dm*s^6*u*v^2 - 32*C*cm*dm*s^5*u^2*v + 32*C*cm*dm*s^5*u*v + 32*C*cm*dm*s^5*v^3 + 64*C*cm*dm*s^4*u*v^2 + 144*C*cm*dm*s^4*v^2 - 96*C*cm*dm*s^3*t*v^2 + 48*C*cm*dm*s^3*θ*v^2 + 40*C*cm*dm*s^3*u^2*v - 136*C*cm*dm*s^3*u*v - 48*C*cm*dm*s^3*v^3 + 96*C*cm*dm*s^3*v - 48*C*cm*dm*s^2*t*u*v + 48*C*cm*dm*s^2*t*v + 24*C*cm*dm*s^2*θ*u*v - 24*C*cm*dm*s^2*θ*v - 24*C*cm*dm*s^2*u*v^2 + 24*C*cm*dm*s^2*v^2 - 32*C*dm*s^6*u*v^2 + 16*C*dm*s^5*u^2*v - 16*C*dm*s^5*u*v - 16*C*dm*s^5*v^3 + 8*C*dm*s^4*u*v^2 - 24*C*dm*s^4*v^2 - 8*C*dm*s^3*u^2*v + 8*C*dm*s^3*u*v) * hK4 +
    (-256*C*c^8*dm*s^2*u^3 + 256*C*c^8*dm*s*u^2*v - 256*C*c^7*cm*dm*s^2*u^3 + 256*C*c^7*cm*dm*s*u^2*v - 512*C*c^7*dm*s^3*u^2*v + 384*C*c^7*dm*s^2*u^3 - 256*C*c^7*dm*s^2*u^2 + 256*C*c^7*dm*s^2*u*v^2 - 640*C*c^7*dm*s*u^2*v + 128*C*c^7*dm*s*u*v - 512*C*c^6*cm*dm*s^3*u^2*v - 256*C*c^6*cm*dm*s^2*u^2 + 256*C*c^6*cm*dm*s^2*u*v^2 - 256*C*c^6*cm*dm*s*u^2*v + 128*C*c^6*cm*dm*s*u*v + 192*C*c^6*cm*dm*u*v^2 - 256*C*c^6*dm*s^4*u^3 - 256*C*c^6*dm*s^4*u*v^2 + 640*C*c^6*dm*s^3*u^2*v - 256*C*c^6*dm*s^3*u*v + 64*C*c^6*dm*s^2*u^3 + 256*C*c^6*dm*s^2*u^2 - 384*C*c^6*dm*s^2*u*v^2 - 64*C*c^6*dm*s^2*u + 384*C*c^6*dm*s*u^2*v - 256*C*c^6*dm*s*u*v - 256*C*c^5*cm*dm*s^4*u^3 - 256*C*c^5*cm*dm*s^4*u*v^2 + 384*C*c^5*cm*dm*s^3*u^2*v - 256*C*c^5*cm*dm*s^3*u*v + 320*C*c^5*cm*dm*s^2*u^3 - 128*C*c^5*cm*dm*s^2*u^2 - 896*C*c^5*cm*dm*s^2*u*v^2 + 192*C*c^5*cm*dm*s^2*u - 448*C*c^5*cm*dm*s*u^2*v - 64*C*c^5*cm*dm*s*u*v + 192*C*c^5*cm*dm*s*v^3 + 384*C*c^5*cm*dm*t*u*v - 192*C*c^5*cm*dm*θ*u*v - 96*C*c^5*cm*dm*u*v^2 + 96*C*c^5*cm*dm*v^2 - 384*C*c^5*cm*s^2*t*u*v + 192*C*c^5*cm*s^2*θ*u*v - 384*C*c^5*cm*s^2*u^2 - 512*C*c^5*dm*s^5*u^2*v + 256*C*c^5*dm*s^4*u^3 - 256*C*c^5*dm*s^4*u^2 + 128*C*c^5*dm*s^4*u*v^2 - 128*C*c^5*dm*s^3*u^2*v + 128*C*c^5*dm*s^3*v^3 - 288*C*c^5*dm*s^2*u^3 + 192*C*c^5*dm*s^2*u^2 + 32*C*c^5*dm*s^2*u + 192*C*c^5*dm*s^2*v^2 + 192*C*c^5*dm*s*u^2*v + 64*C*c^5*dm*s*u*v - 512*C*c^4*cm*dm*s^5*u^2*v + 128*C*c^4*cm*dm*s^4*u^3 - 256*C*c^4*cm*dm*s^4*u^2 + 512*C*c^4*cm*dm*s^4*u*v^2 + 320*C*c^4*cm*dm*s^3*u^2*v + 256*C*c^4*cm*dm*s^3*u*v - 512*C*c^4*cm*dm*s^3*v^3 + 256*C*c^4*cm*dm*s^3*v - 384*C*c^4*cm*dm*s^2*t*u*v + 192*C*c^4*cm*dm*s^2*θ*u*v - 64*C*c^4*cm*dm*s^2*u^3 + 64*C*c^4*cm*dm*s^2*u*v^2 - 192*C*c^4*cm*dm*s^2*u - 384*C*c^4*cm*dm*s^2*v^2 + 128*C*c^4*cm*dm*s^2 + 384*C*c^4*cm*dm*s*t*v^2 - 192*C*c^4*cm*dm*s*θ*v^2 + 608*C*c^4*cm*dm*s*u^2*v + 128*C*c^4*cm*dm*s*u*v - 192*C*c^4*cm*dm*s*v^3 - 576*C*c^4*cm*dm*t*u*v + 192*C*c^4*cm*dm*t*v + 288*C*c^4*cm*dm*θ*u*v - 96*C*c^4*cm*dm*θ*v - 240*C*c^4*cm*dm*u*v^2 - 384*C*c^4*cm*s^3*t*v^2 + 192*C*c^4*cm*s^3*θ*v^2 - 768*C*c^4*cm*s^3*u*v + 192*C*c^4*cm*s^2*t*u*v - 192*C*c^4*cm*s^2*t*v - 96*C*c^4*cm*s^2*θ*u*v + 96*C*c^4*cm*s^2*θ*v + 192*C*c^4*cm*s^2*u^2 - 384*C*c^4*cm*s^2*u - 256*C*c^4*dm*s^6*u*v^2 + 256*C*c^4*dm*s^5*u^2*v - 256*C*c^4*dm*s^5*u*v - 128*C*c^4*dm*s^5*v^3 + 64*C*c^4*dm*s^4*u^3 + 128*C*c^4*dm*s^4*u^2 - 128*C*c^4*dm*s^4*u*v^2 - 64*C*c^4*dm*s^4*u - 256*C*c^4*dm*s^4*v^2 - 32*C*c^4*dm*s^3*u^2*v + 128*C*c^4*dm*s^3*u*v - 192*C*c^4*dm*s^3*v^3 - 96*C*c^4*dm*s^3*v + 48*C*c^4*dm*s^2*u^3 - 192*C*c^4*dm*s^2*u^2 + 192*C*c^4*dm*s^2*u*v^2 + 64*C*c^4*dm*s^2*u - 288*C*c^4*dm*s^2*v^2 - 240*C*c^4*dm*s*u^2*v + 128*C*c^4*dm*s*u*v - 256*C*c^3*cm*dm*s^6*u*v^2 + 256*C*c^3*cm*dm*s^5*u^2*v - 256*C*c^3*cm*dm*s^5*u*v + 128*C*c^3*cm*dm*s^5*v^3 + 128*C*c^3*cm*dm*s^4*u^3 - 128*C*c^3*cm*dm*s^4*u*v^2 - 64*C*c^3*cm*dm*s^4*u + 256*C*c^3*cm*dm*s^4*v^2 - 384*C*c^3*cm*dm*s^3*t*v^2 + 192*C*c^3*cm*dm*s^3*θ*v^2 - 448*C*c^3*cm*dm*s^3*u*v + 448*C*c^3*cm*dm*s^3*v^3 - 160*C*c^3*cm*dm*s^3*v - 192*C*c^3*cm*dm*s^2*t*v + 96*C*c^3*cm*dm*s^2*θ*v - 112*C*c^3*cm*dm*s^2*u^3 + 448*C*c^3*cm*dm*s^2*u^2 + 640*C*c^3*cm*dm*s^2*u*v^2 - 416*C*c^3*cm*dm*s^2*u + 480*C*c^3*cm*dm*s^2*v^2 - 768*C*c^3*cm*dm*s*t*v^2 + 384*C*c^3*cm*dm*s*θ*v^2 - 64*C*c^3*cm*dm*s*u^2*v - 592*C*c^3*cm*dm*s*u*v - 144*C*c^3*cm*dm*s*v^3 + 192*C*c^3*cm*dm*s*v + 96*C*c^3*cm*dm*t*u*v - 192*C*c^3*cm*dm*t*v - 48*C*c^3*cm*dm*θ*u*v + 96*C*c^3*cm*dm*θ*v + 120*C*c^3*cm*dm*u*v^2 - 120*C*c^3*cm*dm*v^2 - 384*C*c^3*cm*s^4*v^2 + 384*C*c^3*cm*s^3*t*v^2 - 192*C*c^3*cm*s^3*θ*v^2 + 384*C*c^3*cm*s^3*u*v - 384*C*c^3*cm*s^3*v + 192*C*c^3*cm*s^2*t*u*v - 96*C*c^3*cm*s^2*θ*u*v + 192*C*c^3*cm*s^2*u^2 - 96*C*c^3*cm*s^2 + 256*C*c^3*dm*s^5*u^2*v - 128*C*c^3*dm*s^4*u^3 + 128*C*c^3*dm*s^4*u^2 + 128*C*c^3*dm*s^4*u*v^2 - 32*C*c^3*dm*s^3*u^2*v + 96*C*c^3*dm*s^3*u*v + 32*C*c^3*dm*s^3*v^3 + 72*C*c^3*dm*s^2*u^3 - 48*C*c^3*dm*s^2*u^2 - 48*C*c^3*dm*s^2*u*v^2 - 16*C*c^3*dm*s^2*u + 48*C*c^3*dm*s^2*v^2 + 24*C*c^3*dm*s*u^2*v - 56*C*c^3*dm*s*u*v + 128*C*c^2*cm*dm*s^6*u*v^2 + 128*C*c^2*cm*dm*s^5*u^2*v - 64*C*c^2*cm*dm*s^5*v^3 - 64*C*c^2*cm*dm*s^4*u^3 + 128*C*c^2*cm*dm*s^4*u^2 + 64*C*c^2*cm*dm*s^4*u*v^2 - 32*C*c^2*cm*dm*s^4*u - 320*C*c^2*cm*dm*s^4*v^2 + 192*C*c^2*cm*dm*s^3*t*v^2 - 96*C*c^2*cm*dm*s^3*θ*v^2 - 160*C*c^2*cm*dm*s^3*u^2*v + 320*C*c^2*cm*dm*s^3*u*v - 64*C*c^2*cm*dm*s^3*v^3 - 336*C*c^2*cm*dm*s^3*v + 192*C*c^2*cm*dm*s^2*t*u*v - 96*C*c^2*cm*dm*s^2*t*v - 96*C*c^2*cm*dm*s^2*θ*u*v + 48*C*c^2*cm*dm*s^2*θ*v + 32*C*c^2*cm*dm*s^2*u^3 - 144*C*c^2*cm*dm*s^2*u^2 - 320*C*c^2*cm*dm*s^2*u*v^2 + 320*C*c^2*cm*dm*s^2*u - 480*C*c^2*cm*dm*s^2*v^2 - 160*C*c^2*cm*dm*s^2 + 480*C*c^2*cm*dm*s*t*v^2 - 240*C*c^2*cm*dm*s*θ*v^2 - 136*C*c^2*cm*dm*s*u^2*v + 536*C*c^2*cm*dm*s*u*v + 192*C*c^2*cm*dm*s*v^3 - 288*C*c^2*cm*dm*s*v + 144*C*c^2*cm*dm*t*u*v - 48*C*c^2*cm*dm*t*v - 72*C*c^2*cm*dm*θ*u*v + 24*C*c^2*cm*dm*θ*v + 48*C*c^2*cm*dm*u*v^2 + 192*C*c^2*cm*s^4*v^2 + 192*C*c^2*cm*s^3*u*v - 96*C*c^2*cm*s^2*t*u*v + 96*C*c^2*cm*s^2*t*v + 48*C*c^2*cm*s^2*θ*u*v - 48*C*c^2*cm*s^2*θ*v - 96*C*c^2*cm*s^2*u^2 + 192*C*c^2*cm*s^2*u - 48*C*c^2*cm*s^2 + 128*C*c^2*dm*s^6*u*v^2 - 128*C*c^2*dm*s^5*u^2*v + 128*C*c^2*dm*s^5*u*v + 64*C*c^2*dm*s^5*v^3 + 16*C*c^2*dm*s^4*u^3 - 64*C*c^2*dm*s^4*u^2 + 16*C*c^2*dm*s^4*u*v^2 + 32*C*c^2*dm*s^4*u + 128*C*c^2*dm*s^4*v^2 - 8*C*c^2*dm*s^3*u^2*v - 64*C*c^2*dm*s^3*u*v + 48*C*c^2*dm*s^3*v^3 + 48*C*c^2*dm*s^3*v - 20*C*c^2*dm*s^2*u^3 + 48*C*c^2*dm*s^2*u^2 - 24*C*c^2*dm*s^2*u*v^2 - 20*C*c^2*dm*s^2*u + 72*C*c^2*dm*s^2*v^2 + 32*C*c^2*dm*s*u^2*v - 16*C*c^2*dm*s*u*v + 64*C*c*cm*dm*s^6*u*v^2 - 64*C*c*cm*dm*s^5*u^2*v + 64*C*c*cm*dm*s^5*u*v - 32*C*c*cm*dm*s^5*v^3 - 16*C*c*cm*dm*s^4*u^3 - 144*C*c*cm*dm*s^4*u*v^2 + 16*C*c*cm*dm*s^4*u - 64*C*c*cm*dm*s^4*v^2 + 96*C*c*cm*dm*s^3*t*v^2 - 48*C*c*cm*dm*s^3*θ*v^2 - 24*C*c*cm*dm*s^3*u^2*v + 128*C*c*cm*dm*s^3*u*v - 16*C*c*cm*dm*s^3*v^3 + 40*C*c*cm*dm*s^3*v + 48*C*c*cm*dm*s^2*t*v - 24*C*c*cm*dm*s^2*θ*v + 12*C*c*cm*dm*s^2*u^3 - 104*C*c*cm*dm*s^2*u^2 + 40*C*c*cm*dm*s^2*u*v^2 + 92*C*c*cm*dm*s^2*u + 168*C*c*cm*dm*s^2*v^2 - 96*C*c*cm*dm*s*t*v^2 + 48*C*c*cm*dm*s*θ*v^2 + 40*C*c*cm*dm*s*u^2*v - 136*C*c*cm*dm*s*u*v - 48*C*c*cm*dm*s*v^3 + 96*C*c*cm*dm*s*v - 48*C*c*cm*dm*t*u*v + 48*C*c*cm*dm*t*v + 24*C*c*cm*dm*θ*u*v - 24*C*c*cm*dm*θ*v - 24*C*c*cm*dm*u*v^2 + 24*C*c*cm*dm*v^2 + 96*C*c*cm*s^4*v^2 - 96*C*c*cm*s^3*t*v^2 + 48*C*c*cm*s^3*θ*v^2 - 96*C*c*cm*s^3*u*v + 96*C*c*cm*s^3*v - 24*C*c*cm*s^2*t*u*v + 12*C*c*cm*s^2*θ*u*v - 24*C*c*cm*s^2*u^2 + 24*C*c*cm*s^2 - 32*C*c*dm*s^5*u^2*v + 16*C*c*dm*s^4*u^3 - 16*C*c*dm*s^4*u^2 - 40*C*c*dm*s^4*u*v^2 + 24*C*c*dm*s^3*u^2*v - 24*C*c*dm*s^3*u*v - 16*C*c*dm*s^3*v^3 - 6*C*c*dm*s^2*u^3 + 4*C*c*dm*s^2*u^2 + 8*C*c*dm*s^2*u*v^2 + 2*C*c*dm*s^2*u - 24*C*c*dm*s^2*v^2 - 8*C*c*dm*s*u^2*v + 8*C*c*dm*s*u*v - 32*C*cm*dm*s^6*u*v^2 + 16*C*cm*dm*s^5*v^3 + 8*C*cm*dm*s^4*u^3 - 16*C*cm*dm*s^4*u^2 + 48*C*cm*dm*s^4*u*v^2 + 8*C*cm*dm*s^4*u + 80*C*cm*dm*s^4*v^2 - 48*C*cm*dm*s^3*t*v^2 + 24*C*cm*dm*s^3*θ*v^2 + 28*C*cm*dm*s^3*u^2*v - 96*C*cm*dm*s^3*u*v + 68*C*cm*dm*s^3*v - 24*C*cm*dm*s^2*t*u*v + 24*C*cm*dm*s^2*t*v + 12*C*cm*dm*s^2*θ*u*v - 12*C*cm*dm*s^2*θ*v - 4*C*cm*dm*s^2*u^3 + 40*C*cm*dm*s^2*u^2 - 68*C*cm*dm*s^2*u + 32*C*cm*dm*s^2 - 48*C*cm*s^4*v^2 + 24*C*cm*s^3*t*v^2 - 12*C*cm*s^3*θ*v^2 + 12*C*cm*s^2*t*u*v - 12*C*cm*s^2*t*v - 6*C*cm*s^2*θ*u*v + 6*C*cm*s^2*θ*v + 12*C*cm*s^2*u^2 - 24*C*cm*s^2*u + 12*C*cm*s^2 - 16*C*dm*s^6*u*v^2 + 16*C*dm*s^5*u^2*v - 16*C*dm*s^5*u*v - 8*C*dm*s^5*v^3 - 4*C*dm*s^4*u^3 + 8*C*dm*s^4*u^2 + 8*C*dm*s^4*u*v^2 - 4*C*dm*s^4*u - 16*C*dm*s^4*v^2 - 6*C*dm*s^3*u^2*v + 12*C*dm*s^3*u*v - 6*C*dm*s^3*v + 2*C*dm*s^2*u^3 - 4*C*dm*s^2*u^2 + 2*C*dm*s^2*u) * ha1 +
    (-256*C*c^8*dm*s^2*u^3 + 256*C*c^8*dm*s*u^2*v - 512*C*c^7*dm*s^3*u^2*v - 256*C*c^7*dm*s^2*u^3 - 256*C*c^7*dm*s^2*u^2 + 256*C*c^7*dm*s^2*u*v^2 + 128*C*c^7*dm*s*u*v + 192*C*c^7*dm*u*v^2 - 256*C*c^6*dm*s^4*u^3 - 256*C*c^6*dm*s^4*u*v^2 + 384*C*c^6*dm*s^3*u^2*v - 256*C*c^6*dm*s^3*u*v + 320*C*c^6*dm*s^2*u^3 - 384*C*c^6*dm*s^2*u^2 - 640*C*c^6*dm*s^2*u*v^2 + 192*C*c^6*dm*s^2*u - 704*C*c^6*dm*s*u^2*v + 64*C*c^6*dm*s*u*v + 192*C*c^6*dm*s*v^3 + 384*C*c^6*dm*t*u*v - 192*C*c^6*dm*θ*u*v + 96*C*c^6*dm*u*v^2 + 96*C*c^6*dm*v^2 - 384*C*c^6*s^2*t*u*v + 192*C*c^6*s^2*θ*u*v - 384*C*c^6*s^2*u^2 - 512*C*c^5*dm*s^5*u^2*v - 128*C*c^5*dm*s^4*u^3 - 256*C*c^5*dm*s^4*u^2 + 768*C*c^5*dm*s^4*u*v^2 + 960*C*c^5*dm*s^3*u^2*v + 256*C*c^5*dm*s^3*u*v - 512*C*c^5*dm*s^3*v^3 + 256*C*c^5*dm*s^3*v - 384*C*c^5*dm*s^2*t*u*v + 192*C*c^5*dm*s^2*θ*u*v + 256*C*c^5*dm*s^2*u^3 - 128*C*c^5*dm*s^2*u^2 - 448*C*c^5*dm*s^2*u*v^2 - 384*C*c^5*dm*s^2*v^2 + 128*C*c^5*dm*s^2 + 384*C*c^5*dm*s*t*v^2 - 192*C*c^5*dm*s*θ*v^2 + 160*C*c^5*dm*s*u^2*v + 64*C*c^5*dm*s*u*v - 192*C*c^5*dm*t*u*v + 192*C*c^5*dm*t*v + 96*C*c^5*dm*θ*u*v - 96*C*c^5*dm*θ*v - 336*C*c^5*dm*u*v^2 + 96*C*c^5*dm*v^2 - 384*C*c^5*s^3*t*v^2 + 192*C*c^5*s^3*θ*v^2 - 768*C*c^5*s^3*u*v - 192*C*c^5*s^2*t*u*v - 192*C*c^5*s^2*t*v + 96*C*c^5*s^2*θ*u*v + 96*C*c^5*s^2*θ*v - 192*C*c^5*s^2*u^2 - 384*C*c^5*s^2*u - 256*C*c^4*dm*s^6*u*v^2 + 256*C*c^4*dm*s^5*u^2*v - 256*C*c^4*dm*s^5*u*v + 128*C*c^4*dm*s^5*v^3 + 256*C*c^4*dm*s^4*u^3 - 256*C*c^4*dm*s^4*u^2 + 128*C*c^4*dm*s^4*u*v^2 - 64*C*c^4*dm*s^4*u + 256*C*c^4*dm*s^4*v^2 - 384*C*c^4*dm*s^3*t*v^2 + 192*C*c^4*dm*s^3*θ*v^2 - 576*C*c^4*dm*s^3*u^2*v + 64*C*c^4*dm*s^3*u*v + 320*C*c^4*dm*s^3*v^3 + 96*C*c^4*dm*s^3*v + 384*C*c^4*dm*s^2*t*u*v - 192*C*c^4*dm*s^2*t*v - 192*C*c^4*dm*s^2*θ*u*v + 96*C*c^4*dm*s^2*θ*v - 176*C*c^4*dm*s^2*u^3 + 448*C*c^4*dm*s^2*u^2 + 1088*C*c^4*dm*s^2*u*v^2 - 608*C*c^4*dm*s^2*u + 288*C*c^4*dm*s^2*v^2 + 128*C*c^4*dm*s^2 - 384*C*c^4*dm*s*t*v^2 + 192*C*c^4*dm*s*θ*v^2 + 544*C*c^4*dm*s*u^2*v - 464*C*c^4*dm*s*u*v - 336*C*c^4*dm*s*v^3 + 192*C*c^4*dm*s*v - 480*C*c^4*dm*t*u*v + 240*C*c^4*dm*θ*u*v - 120*C*c^4*dm*u*v^2 - 120*C*c^4*dm*v^2 - 384*C*c^4*s^4*v^2 - 384*C*c^4*s^3*u*v - 384*C*c^4*s^3*v + 384*C*c^4*s^2*t*u*v - 192*C*c^4*s^2*t*v - 192*C*c^4*s^2*θ*u*v + 96*C*c^4*s^2*θ*v + 384*C*c^4*s^2*u^2 - 384*C*c^4*s^2*u - 96*C*c^4*s^2 + 384*C*c^3*dm*s^6*u*v^2 + 384*C*c^3*dm*s^5*u^2*v - 192*C*c^3*dm*s^5*v^3 + 64*C*c^3*dm*s^4*u^3 + 128*C*c^3*dm*s^4*u^2 - 704*C*c^3*dm*s^4*u*v^2 - 96*C*c^3*dm*s^4*u - 448*C*c^3*dm*s^4*v^2 + 576*C*c^3*dm*s^3*t*v^2 - 288*C*c^3*dm*s^3*θ*v^2 - 288*C*c^3*dm*s^3*u^2*v + 320*C*c^3*dm*s^3*u*v + 576*C*c^3*dm*s^3*v^3 - 496*C*c^3*dm*s^3*v + 192*C*c^3*dm*s^2*t*u*v + 96*C*c^3*dm*s^2*t*v - 96*C*c^3*dm*s^2*θ*u*v - 48*C*c^3*dm*s^2*θ*v - 80*C*c^3*dm*s^2*u^3 + 304*C*c^3*dm*s^2*u^2 + 128*C*c^3*dm*s^2*u*v^2 - 96*C*c^3*dm*s^2*u + 288*C*c^3*dm*s^2*v^2 - 160*C*c^3*dm*s^2 - 288*C*c^3*dm*s*t*v^2 + 144*C*c^3*dm*s*θ*v^2 - 200*C*c^3*dm*s*u^2*v - 56*C*c^3*dm*s*u*v + 48*C*c^3*dm*s*v^3 - 96*C*c^3*dm*s*v + 240*C*c^3*dm*t*u*v - 240*C*c^3*dm*t*v - 120*C*c^3*dm*θ*u*v + 120*C*c^3*dm*θ*v + 168*C*c^3*dm*u*v^2 - 120*C*c^3*dm*v^2 - 192*C*c^3*s^4*v^2 + 384*C*c^3*s^3*t*v^2 - 192*C*c^3*s^3*θ*v^2 + 576*C*c^3*s^3*u*v - 384*C*c^3*s^3*v + 96*C*c^3*s^2*t*u*v + 96*C*c^3*s^2*t*v - 48*C*c^3*s^2*θ*u*v - 48*C*c^3*s^2*θ*v + 96*C*c^3*s^2*u^2 + 192*C*c^3*s^2*u - 144*C*c^3*s^2 - 64*C*c^2*dm*s^6*u*v^2 - 192*C*c^2*dm*s^5*u^2*v + 192*C*c^2*dm*s^5*u*v + 32*C*c^2*dm*s^5*v^3 - 80*C*c^2*dm*s^4*u^3 + 128*C*c^2*dm*s^4*u^2 + 240*C*c^2*dm*s^4*u*v^2 - 16*C*c^2*dm*s^4*u + 192*C*c^2*dm*s^4*v^2 - 96*C*c^2*dm*s^3*t*v^2 + 48*C*c^2*dm*s^3*θ*v^2 + 168*C*c^2*dm*s^3*u^2*v - 160*C*c^2*dm*s^3*u*v - 368*C*c^2*dm*s^3*v^3 + 88*C*c^2*dm*s^3*v - 192*C*c^2*dm*s^2*t*u*v + 144*C*c^2*dm*s^2*t*v + 96*C*c^2*dm*s^2*θ*u*v - 72*C*c^2*dm*s^2*θ*v + 44*C*c^2*dm*s^2*u^3 - 248*C*c^2*dm*s^2*u^2 - 472*C*c^2*dm*s^2*u*v^2 + 412*C*c^2*dm*s^2*u - 264*C*c^2*dm*s^2*v^2 - 160*C*c^2*dm*s^2 + 384*C*c^2*dm*s*t*v^2 - 192*C*c^2*dm*s*θ*v^2 - 96*C*c^2*dm*s*u^2*v + 400*C*c^2*dm*s*u*v + 144*C*c^2*dm*s*v^3 - 192*C*c^2*dm*s*v + 96*C*c^2*dm*t*u*v - 48*C*c^2*dm*θ*u*v + 24*C*c^2*dm*u*v^2 + 24*C*c^2*dm*v^2 + 288*C*c^2*s^4*v^2 - 96*C*c^2*s^3*t*v^2 + 48*C*c^2*s^3*θ*v^2 + 96*C*c^2*s^3*u*v + 96*C*c^2*s^3*v - 120*C*c^2*s^2*t*u*v + 96*C*c^2*s^2*t*v + 60*C*c^2*s^2*θ*u*v - 48*C*c^2*s^2*θ*v - 120*C*c^2*s^2*u^2 + 192*C*c^2*s^2*u - 24*C*c^2*s^2 - 96*C*c*dm*s^6*u*v^2 - 64*C*c*dm*s^5*u^2*v + 48*C*c*dm*s^5*v^3 - 8*C*c*dm*s^4*u^3 - 16*C*c*dm*s^4*u^2 + 32*C*c*dm*s^4*u*v^2 + 24*C*c*dm*s^4*u + 112*C*c*dm*s^4*v^2 - 144*C*c*dm*s^3*t*v^2 + 72*C*c*dm*s^3*θ*v^2 + 20*C*c*dm*s^3*u^2*v - 96*C*c*dm*s^3*u*v - 64*C*c*dm*s^3*v^3 + 108*C*c*dm*s^3*v - 24*C*c*dm*s^2*t*u*v - 24*C*c*dm*s^2*t*v + 12*C*c*dm*s^2*θ*u*v + 12*C*c*dm*s^2*θ*v + 8*C*c*dm*s^2*u^3 - 64*C*c*dm*s^2*u^2 + 64*C*c*dm*s^2*u*v^2 + 24*C*c*dm*s^2*u + 96*C*c*dm*s^2*v^2 + 32*C*c*dm*s^2 - 96*C*c*dm*s*t*v^2 + 48*C*c*dm*s*θ*v^2 + 40*C*c*dm*s*u^2*v - 136*C*c*dm*s*u*v - 48*C*c*dm*s*v^3 + 96*C*c*dm*s*v - 48*C*c*dm*t*u*v + 48*C*c*dm*t*v + 24*C*c*dm*θ*u*v - 24*C*c*dm*θ*v - 24*C*c*dm*u*v^2 + 24*C*c*dm*v^2 + 48*C*c*s^4*v^2 - 72*C*c*s^3*t*v^2 + 36*C*c*s^3*θ*v^2 - 96*C*c*s^3*u*v + 96*C*c*s^3*v - 12*C*c*s^2*t*u*v - 12*C*c*s^2*t*v + 6*C*c*s^2*θ*u*v + 6*C*c*s^2*θ*v - 12*C*c*s^2*u^2 - 24*C*c*s^2*u + 36*C*c*s^2 + 32*C*dm*s^6*u*v^2 + 32*C*dm*s^5*u^2*v - 32*C*dm*s^5*u*v - 16*C*dm*s^5*v^3 + 8*C*dm*s^4*u^3 - 16*C*dm*s^4*u^2 - 16*C*dm*s^4*u*v^2 + 8*C*dm*s^4*u - 64*C*dm*s^4*v^2 + 48*C*dm*s^3*t*v^2 - 24*C*dm*s^3*θ*v^2 - 12*C*dm*s^3*u^2*v + 40*C*dm*s^3*u*v + 48*C*dm*s^3*v^3 - 28*C*dm*s^3*v + 24*C*dm*s^2*t*u*v - 24*C*dm*s^2*t*v - 12*C*dm*s^2*θ*u*v + 12*C*dm*s^2*θ*v - 4*C*dm*s^2*u^3 + 40*C*dm*s^2*u^2 + 24*C*dm*s^2*u*v^2 - 68*C*dm*s^2*u - 24*C*dm*s^2*v^2 + 32*C*dm*s^2 - 48*C*s^4*v^2 + 24*C*s^3*t*v^2 - 12*C*s^3*θ*v^2 + 12*C*s^2*t*u*v - 12*C*s^2*t*v - 6*C*s^2*θ*u*v + 6*C*s^2*θ*v + 12*C*s^2*u^2 - 24*C*s^2*u + 12*C*s^2) * hcm +
    (-512*C*c^9*s^2*u^3 + 512*C*c^9*s*u^2*v - 1024*C*c^8*s^3*u^2*v - 512*C*c^8*s^2*u^2 + 512*C*c^8*s^2*u*v^2 - 512*C*c^8*s*u^2*v + 256*C*c^8*s*u*v + 192*C*c^8*u*v^2 - 512*C*c^7*s^4*u^3 - 512*C*c^7*s^4*u*v^2 + 1280*C*c^7*s^3*u^2*v - 512*C*c^7*s^3*u*v + 896*C*c^7*s^2*u^3 - 256*C*c^7*s^2*u^2 - 896*C*c^7*s^2*u*v^2 + 128*C*c^7*s^2*u - 960*C*c^7*s*u^2*v - 128*C*c^7*s*u*v + 192*C*c^7*s*v^3 + 384*C*c^7*t*u*v - 192*C*c^7*θ*u*v + 96*C*c^7*v^2 - 1024*C*c^6*s^5*u^2*v - 512*C*c^6*s^4*u^2 + 1280*C*c^6*s^4*u*v^2 + 768*C*c^6*s^3*u^2*v + 384*C*c^6*s^3*u*v - 384*C*c^6*s^3*v^3 + 256*C*c^6*s^3*v - 384*C*c^6*s^2*t*u*v + 192*C*c^6*s^2*θ*u*v - 128*C*c^6*s^2*u^3 + 512*C*c^6*s^2*u^2 - 512*C*c^6*s^2*u*v^2 - 128*C*c^6*s^2*u - 192*C*c^6*s^2*v^2 + 128*C*c^6*s^2 + 384*C*c^6*s*t*v^2 - 192*C*c^6*s*θ*v^2 + 1088*C*c^6*s*u^2*v - 160*C*c^6*s*u*v - 96*C*c^6*s*v^3 - 384*C*c^6*t*u*v + 192*C*c^6*t*v + 192*C*c^6*θ*u*v - 96*C*c^6*θ*v - 384*C*c^6*u*v^2 + 48*C*c^6*v^2 - 512*C*c^5*s^6*u*v^2 + 768*C*c^5*s^5*u^2*v - 512*C*c^5*s^5*u*v + 640*C*c^5*s^4*u^3 - 256*C*c^5*s^4*u^2 - 256*C*c^5*s^4*u*v^2 - 128*C*c^5*s^4*u - 384*C*c^5*s^3*t*v^2 + 192*C*c^5*s^3*θ*v^2 - 1600*C*c^5*s^3*u^2*v - 64*C*c^5*s^3*u*v + 512*C*c^5*s^3*v^3 - 128*C*c^5*s^3*v + 576*C*c^5*s^2*t*u*v - 192*C*c^5*s^2*t*v - 288*C*c^5*s^2*θ*u*v + 96*C*c^5*s^2*θ*v - 544*C*c^5*s^2*u^3 + 512*C*c^5*s^2*u^2 + 1504*C*c^5*s^2*u*v^2 - 512*C*c^5*s^2*u + 384*C*c^5*s^2*v^2 + 64*C*c^5*s^2 - 576*C*c^5*s*t*v^2 + 288*C*c^5*s*θ*v^2 + 416*C*c^5*s*u^2*v - 304*C*c^5*s*u*v - 336*C*c^5*s*v^3 + 192*C*c^5*s*v - 384*C*c^5*t*u*v - 96*C*c^5*t*v + 192*C*c^5*θ*u*v + 48*C*c^5*θ*v + 48*C*c^5*u*v^2 - 168*C*c^5*v^2 + 768*C*c^4*s^6*u*v^2 + 512*C*c^4*s^5*u^2*v + 128*C*c^4*s^5*u*v - 128*C*c^4*s^5*v^3 - 128*C*c^4*s^4*u^3 + 512*C*c^4*s^4*u^2 - 1152*C*c^4*s^4*u*v^2 - 128*C*c^4*s^4*u - 448*C*c^4*s^4*v^2 + 768*C*c^4*s^3*t*v^2 - 384*C*c^4*s^3*θ*v^2 + 320*C*c^4*s^3*u^2*v + 256*C*c^4*s^3*u*v + 256*C*c^4*s^3*v^3 - 640*C*c^4*s^3*v + 192*C*c^4*s^2*t*v - 96*C*c^4*s^2*θ*v + 128*C*c^4*s^2*u^3 - 160*C*c^4*s^2*u^2 - 272*C*c^4*s^2*u*v^2 + 256*C*c^4*s^2*u - 96*C*c^4*s^2*v^2 - 224*C*c^4*s^2 - 96*C*c^4*s*t*v^2 + 48*C*c^4*s*θ*v^2 - 688*C*c^4*s*u^2*v + 248*C*c^4*s*u*v + 216*C*c^4*s*v^3 - 192*C*c^4*s*v + 480*C*c^4*t*u*v - 240*C*c^4*t*v - 240*C*c^4*θ*u*v + 120*C*c^4*θ*v + 228*C*c^4*u*v^2 - 60*C*c^4*v^2 - 128*C*c^3*s^6*u*v^2 - 512*C*c^3*s^5*u^2*v + 320*C*c^3*s^5*u*v + 192*C*c^3*s^5*v^3 - 224*C*c^3*s^4*u^3 + 128*C*c^3*s^4*u^2 + 736*C*c^3*s^4*u*v^2 + 64*C*c^3*s^4*u + 544*C*c^3*s^4*v^2 - 384*C*c^3*s^3*t*v^2 + 192*C*c^3*s^3*θ*v^2 + 368*C*c^3*s^3*u^2*v - 224*C*c^3*s^3*u*v - 576*C*c^3*s^3*v^3 + 384*C*c^3*s^3*v - 288*C*c^3*s^2*t*u*v + 96*C*c^3*s^2*t*v + 144*C*c^3*s^2*θ*u*v - 48*C*c^3*s^2*θ*v + 136*C*c^3*s^2*u^3 - 400*C*c^3*s^2*u^2 - 608*C*c^3*s^2*u*v^2 + 424*C*c^3*s^2*u - 288*C*c^3*s^2*v^2 - 80*C*c^3*s^2 + 528*C*c^3*s*t*v^2 - 264*C*c^3*s*θ*v^2 + 60*C*c^3*s*u^2*v + 356*C*c^3*s*u*v + 120*C*c^3*s*v^3 - 144*C*c^3*s*v - 24*C*c^3*t*u*v + 120*C*c^3*t*v + 12*C*c^3*θ*u*v - 60*C*c^3*θ*v - 60*C*c^3*u*v^2 + 84*C*c^3*v^2 - 192*C*c^2*s^6*u*v^2 - 96*C*c^2*s^5*u*v - 32*C*c^2*s^5*v^3 + 64*C*c^2*s^4*u^3 - 160*C*c^2*s^4*u^2 - 16*C*c^2*s^4*u*v^2 + 64*C*c^2*s^4*u - 48*C*c^2*s^4*v^2 - 96*C*c^2*s^3*t*v^2 + 48*C*c^2*s^3*θ*v^2 - 144*C*c^2*s^3*u^2*v - 24*C*c^2*s^3*u*v + 152*C*c^2*s^3*v^3 + 112*C*c^2*s^3*v + 72*C*c^2*s^2*t*u*v - 96*C*c^2*s^2*t*v - 36*C*c^2*s^2*θ*u*v + 48*C*c^2*s^2*θ*v - 40*C*c^2*s^2*u^3 + 112*C*c^2*s^2*u^2 + 284*C*c^2*s^2*u*v^2 - 200*C*c^2*s^2*u + 276*C*c^2*s^2*v^2 + 112*C*c^2*s^2 - 288*C*c^2*s*t*v^2 + 144*C*c^2*s*θ*v^2 + 112*C*c^2*s*u^2*v - 344*C*c^2*s*u*v - 120*C*c^2*s*v^3 + 192*C*c^2*s*v - 96*C*c^2*t*u*v + 48*C*c^2*t*v + 48*C*c^2*θ*u*v - 24*C*c^2*θ*v - 36*C*c^2*u*v^2 + 12*C*c^2*v^2 + 64*C*c*s^6*u*v^2 + 80*C*c*s^5*u^2*v - 48*C*c*s^5*u*v - 48*C*c*s^5*v^3 + 24*C*c*s^4*u^3 - 16*C*c*s^4*u^2 - 64*C*c*s^4*u*v^2 - 8*C*c*s^4*u - 136*C*c*s^4*v^2 + 120*C*c*s^3*t*v^2 - 60*C*c*s^3*θ*v^2 - 12*C*c*s^3*u^2*v + 68*C*c*s^3*u*v + 64*C*c*s^3*v^3 - 88*C*c*s^3*v + 36*C*c*s^2*t*u*v - 12*C*c*s^2*t*v - 18*C*c*s^2*θ*u*v + 6*C*c*s^2*θ*v - 12*C*c*s^2*u^3 + 72*C*c*s^2*u^2 - 76*C*c*s^2*u - 96*C*c*s^2*v^2 + 16*C*c*s^2 + 48*C*c*s*t*v^2 - 24*C*c*s*θ*v^2 - 28*C*c*s*u^2*v + 76*C*c*s*u*v + 24*C*c*s*v^3 - 48*C*c*s*v + 24*C*c*t*u*v - 24*C*c*t*v - 12*C*c*θ*u*v + 12*C*c*θ*v + 12*C*c*u*v^2 - 12*C*c*v^2 - 16*C*s^5*u^2*v + 16*C*s^5*u*v + 16*C*s^5*v^3 - 8*C*s^4*u^3 + 16*C*s^4*u^2 + 8*C*s^4*u*v^2 - 8*C*s^4*u + 40*C*s^4*v^2 - 24*C*s^3*t*v^2 + 12*C*s^3*θ*v^2 + 8*C*s^3*u^2*v - 16*C*s^3*u*v - 24*C*s^3*v^3 + 8*C*s^3*v - 12*C*s^2*t*u*v + 12*C*s^2*t*v + 6*C*s^2*θ*u*v - 6*C*s^2*θ*v + 4*C*s^2*u^3 - 24*C*s^2*u^2 - 12*C*s^2*u*v^2 + 36*C*s^2*u + 12*C*s^2*v^2 - 16*C*s^2) * hdm +
    (512*C*c^9*s^2*u + 192*C*c^9*u - 512*C*c^8*s^4*u - 640*C*c^8*s^2*u + 192*C*c^8*s*v + 96*C*c^8*u + 96*C*c^8 + 1024*C*c^7*s^4*u - 384*C*c^7*s^3*v - 960*C*c^7*s^2*u - 192*C*c^7*s^2 + 384*C*c^7*s*t - 192*C*c^7*s*θ - 384*C*c^7*u + 96*C*c^7 - 512*C*c^6*s^6*u + 384*C*c^6*s^4*u + 320*C*c^6*s^3*v + 1248*C*c^6*s^2*u + 288*C*c^6*s^2 - 384*C*c^6*s*t + 192*C*c^6*s*θ - 384*C*c^6*s*v - 144*C*c^6*u - 144*C*c^6 + 512*C*c^5*s^6*u - 128*C*c^5*s^5*v - 1280*C*c^5*s^4*u - 64*C*c^5*s^4 + 384*C*c^5*s^3*t - 192*C*c^5*s^3*θ + 512*C*c^5*s^3*v + 480*C*c^5*s^2*u + 96*C*c^5*s^2 - 384*C*c^5*s*t + 192*C*c^5*s*θ + 48*C*c^5*s*v + 252*C*c^5*u - 144*C*c^5 + 256*C*c^4*s^6*u + 128*C*c^4*s^5*v + 160*C*c^4*s^4*u + 320*C*c^4*s^4 - 384*C*c^4*s^3*t + 192*C*c^4*s^3*θ - 448*C*c^4*s^3*v - 744*C*c^4*s^2*u - 336*C*c^4*s^2 + 480*C*c^4*s*t - 240*C*c^4*s*θ + 228*C*c^4*s*v + 54*C*c^4*u + 54*C*c^4 - 256*C*c^3*s^6*u + 64*C*c^3*s^5*v + 352*C*c^3*s^4*u - 160*C*c^3*s^4 - 136*C*c^3*s^3*v - 20*C*c^3*s^2*u + 132*C*c^3*s^2 - 24*C*c^3*s*t + 12*C*c^3*s*θ - 60*C*c^3*s*v - 66*C*c^3*u + 54*C*c^3 - 32*C*c^2*s^6*u - 64*C*c^2*s^5*v - 72*C*c^2*s^4*u - 64*C*c^2*s^4 + 96*C*c^2*s^3*t - 48*C*c^2*s^3*θ + 140*C*c^2*s^3*v + 142*C*c^2*s^2*u + 42*C*c^2*s^2 - 96*C*c^2*s*t + 48*C*c^2*s*θ - 36*C*c^2*s*v - 6*C*c^2*u - 6*C*c^2 + 32*C*c*s^6*u - 8*C*c*s^5*v - 24*C*c*s^4*u + 44*C*c*s^4 - 24*C*c*s^3*t + 12*C*c*s^3*θ + 8*C*c*s^3*v - 12*C*c*s^2*u - 36*C*c*s^2 + 24*C*c*s*t - 12*C*c*s*θ + 12*C*c*s*v + 6*C*c*u - 6*C*c + 8*C*s^5*v + 4*C*s^4*u - 4*C*s^4 - 12*C*s^3*v - 6*C*s^2*u + 6*C*s^2) * huv +
    (-512*C*c^8*s^2*u^3 + 512*C*c^8*s*u^2*v - 1024*C*c^7*s^3*u^2*v - 768*C*c^7*s^2*u^3 - 512*C*c^7*s^2*u^2 + 512*C*c^7*s^2*u - 256*C*c^7*s*u^2*v + 256*C*c^7*s*u*v - 192*C*c^7*u^3 + 192*C*c^7*u + 512*C*c^6*s^4*u^3 - 512*C*c^6*s^4*u + 256*C*c^6*s^3*u^2*v - 512*C*c^6*s^3*u*v + 1024*C*c^6*s^2*u^3 - 512*C*c^6*s^2*u^2 - 512*C*c^6*s^2*u - 896*C*c^6*s*u^2*v + 192*C*c^6*s*v + 384*C*c^6*t*u*v - 192*C*c^6*θ*u*v - 96*C*c^6*u^3 - 96*C*c^6*u^2 + 96*C*c^6*u + 96*C*c^6 - 512*C*c^5*s^4*u^3 + 512*C*c^5*s^4*u + 1024*C*c^5*s^3*u^2*v - 128*C*c^5*s^3*u*v - 128*C*c^5*s^3*v + 704*C*c^5*s^2*u^3 + 448*C*c^5*s^2*u^2 - 704*C*c^5*s^2*u - 64*C*c^5*s^2 - 384*C*c^5*s*t*u^2 + 384*C*c^5*s*t + 192*C*c^5*s*θ*u^2 - 192*C*c^5*s*θ + 352*C*c^5*s*u^2*v + 32*C*c^5*s*u*v - 192*C*c^5*t*u*v + 192*C*c^5*t*v + 96*C*c^5*θ*u*v - 96*C*c^5*θ*v + 192*C*c^5*u^3 - 96*C*c^5*u^2 - 192*C*c^5*u + 96*C*c^5 - 256*C*c^4*s^4*u^3 + 256*C*c^4*s^4*u - 384*C*c^4*s^3*u^2*v + 384*C*c^4*s^3*u*v + 128*C*c^4*s^3*v - 736*C*c^4*s^2*u^3 + 64*C*c^4*s^2*u^2 + 448*C*c^4*s^2*u + 320*C*c^4*s^2 + 384*C*c^4*s*t*u^2 - 384*C*c^4*s*t - 192*C*c^4*s*θ*u^2 + 192*C*c^4*s*θ + 448*C*c^4*s*u^2*v - 384*C*c^4*s*u*v - 192*C*c^4*t*u*v + 96*C*c^4*θ*u*v + 48*C*c^4*u^3 + 48*C*c^4*u^2 - 48*C*c^4*u - 48*C*c^4 + 256*C*c^3*s^4*u^3 - 256*C*c^3*s^4*u - 320*C*c^3*s^3*u^2*v + 64*C*c^3*s^3*u*v + 64*C*c^3*s^3*v - 112*C*c^3*s^2*u^3 + 64*C*c^3*s^2*u^2 + 160*C*c^3*s^2*u - 160*C*c^3*s^2 - 176*C*c^3*s*u^2*v + 128*C*c^3*s*u*v - 48*C*c^3*s*v + 96*C*c^3*t*u*v - 96*C*c^3*t*v - 48*C*c^3*θ*u*v + 48*C*c^3*θ*v - 60*C*c^3*u^3 + 48*C*c^3*u^2 + 60*C*c^3*u - 48*C*c^3 + 32*C*c^2*s^4*u^3 - 32*C*c^2*s^4*u + 144*C*c^2*s^3*u^2*v - 96*C*c^2*s^3*u*v - 64*C*c^2*s^3*v + 160*C*c^2*s^2*u^3 - 32*C*c^2*s^2*u^2 - 80*C*c^2*s^2*u - 64*C*c^2*s^2 - 96*C*c^2*s*t*u^2 + 96*C*c^2*s*t + 48*C*c^2*s*θ*u^2 - 48*C*c^2*s*θ - 64*C*c^2*s*u^2*v + 96*C*c^2*s*u*v - 12*C*c^2*s*v + 24*C*c^2*t*u*v - 12*C*c^2*θ*u*v - 6*C*c^2*u^3 - 6*C*c^2*u^2 + 6*C*c^2*u + 6*C*c^2 - 32*C*c*s^4*u^3 + 32*C*c*s^4*u + 32*C*c*s^3*u^2*v - 8*C*c*s^3*u*v - 8*C*c*s^3*v - 4*C*c*s^2*u^3 - 36*C*c*s^2*u^2 - 4*C*c*s^2*u + 44*C*c*s^2 + 24*C*c*s*t*u^2 - 24*C*c*s*t - 12*C*c*s*θ*u^2 + 12*C*c*s*θ + 26*C*c*s*u^2*v - 38*C*c*s*u*v + 12*C*c*s*v - 12*C*c*t*u*v + 12*C*c*t*v + 6*C*c*θ*u*v - 6*C*c*θ*v + 6*C*c*u^3 - 6*C*c*u^2 - 6*C*c*u + 6*C*c - 16*C*s^3*u^2*v + 8*C*s^3*u*v + 8*C*s^3*v - 8*C*s^2*u^3 + 12*C*s^2*u^2 - 4*C*s^2) * hsc
end AngledSofa.Paper.L1532
