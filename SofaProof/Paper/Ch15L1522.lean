import SofaProof.Theta3.Speed

/-!
# Lemma 15.2.2: the variation of the matching time, and Theorem 13.6.1(c)

This proves Lemma 15.2.2 (`∂θ H₃(θ, u) > 0` for `u ≥ √3`, `Q(u) > 0`), discharging the
obligation `Theta3.ThreeTimeAngle` of `Theta3/Speed.lean`. Through the reduction there it gives
Theorem 13.6.1(b) (`U` strictly decreasing on `I₃`) and Theorem 13.6.1(c) (the zero `θ₃` of
`λs² − 1` in `I₃` is unique) unconditionally.

Notation: `𝖺 = −cos θ`, `s = sin θ`, `b = 𝖺 + 1/2` (`bb`), `Q(z) = b − d z²` (`Q3`).

* The trial switch. `phic`: the closed form `φ = arccos(1/(2ρ)) − arctan(su/b)` with
  `ρ² = b² + s²u²` (the incoming equations rotate `(su, b)` by `φ`); `trialSwitch_eq`
  identifies it with `trialSwitch` of `Speed.lean`. `hasDerivAt_phic`: `φ_θ = (s cos φ +
  𝖺 u sin φ)/w`, `w = b sin φ + s u cos φ` (`= sW`), by differentiating the incoming equation.
  `bb_mul_wI_lt`: `u φ_θ > b` for `u ≥ √3` (the paper's "first phase" estimate).
* The middle phase. `hasDerivAt_sJ3`: `∂θ (s J₃(u)) = I(u) = ∫₁ᵘ gJ`, by differentiation under
  the integral sign. `bb_div_le_gJ`: `gJ(z) ≥ 1/Q(z) ≥ b/z²` for `z ≥ √3`, so `I(u) + b/u`
  increases. `gJ_mul_le`: the weight comparison at `t = 𝖺`, in the variable
  `t(z) = 2(z² − 1)/(z² + 1)`; `hasDerivAt_Gt_tz`, `Gt_one_sub_Gt_zero`: `I(√3) ≥
  J(𝖺)/√(4 − 𝖺²)` with `J(𝖺) = (log(1 − 𝖺) + 𝖺 + 𝖺²)/𝖺²`. `half_sub_le_J`: `J(𝖺) ≥ 1/2 − 𝖺`
  for `𝖺 ≤ 4/5`. The paper bounds the second moment `∫₀¹ t²/(1 − 𝖺t)` by Cauchy–Schwarz; we use
  the closed form and `log(1 − 𝖺) ≥ −𝖺 − 𝖺²/2 − 𝖺³` on `[0, 4/5]` (`fJ_nonneg`).
* `lemma_15_2_2`: the derivative and its sign, for `π/2 < θ ≤ Θ(4/5)`. `H3_strictMonoOn`: the
  integrated form. `threeTimeAngle`: `ThreeTimeAngle`. `theta3_existsUnique_uncond`:
  Theorem 13.6.1(c).

Scope: the paper states (15.14) for `0 ≤ 𝖺 ≤ 4/5`, with a right derivative at the right angle
`𝖺 = 0`. In `Speed.lean` the switch `trialSwitch` is chosen in the open interval `(0, θ/2)`, which
has no root at `θ = π/2` (there `φ = 0`), so `H₃` at the right angle is not the paper's function;
the statements here cover `0 < 𝖺 ≤ 4/5`, which contains `I₃` (`1/3 ≤ 𝖺 ≤ 4/5`).
-/

noncomputable section
namespace AngledSofa
open Real Set Filter Topology
namespace Theta3
namespace L1522
open ThreePhaseMatch

def rho (θ u : ℝ) : ℝ := sqrt (bb θ ^ 2 + (u * sin θ) ^ 2)

def phic (θ u : ℝ) : ℝ := arccos (1 / (2 * rho θ u)) - arctan (u * sin θ / bb θ)

lemma rho_sq (θ u : ℝ) : rho θ u ^ 2 = bb θ ^ 2 + (u * sin θ) ^ 2 := sq_sqrt (by positivity)

lemma bb_le_rho (θ u : ℝ) : bb θ ≤ rho θ u := le_sqrt_of_sq_le (by nlinarith)

lemma rho_nonneg (θ u : ℝ) : 0 ≤ rho θ u := sqrt_nonneg _

section
variable {θ u : ℝ} (hb : 1 / 2 < bb θ) (hv : 0 ≤ u * sin θ)
include hb hv

omit hv in
lemma cos_arctan_eq : cos (arctan (u * sin θ / bb θ)) = bb θ / rho θ u := by
  have hb0 : 0 < bb θ := by linarith
  have hρ := bb_le_rho θ u
  have h2 := rho_sq θ u
  rw [cos_arctan, show 1 + (u * sin θ / bb θ) ^ 2 = (rho θ u / bb θ) ^ 2 by
    field_simp; rw [h2]; ring, sqrt_sq (div_nonneg (rho_nonneg θ u) hb0.le)]
  field_simp

omit hv in
lemma sin_arctan_eq : sin (arctan (u * sin θ / bb θ)) = u * sin θ / rho θ u := by
  have hb0 : 0 < bb θ := by linarith
  have hρ := bb_le_rho θ u
  have h2 := rho_sq θ u
  rw [sin_arctan, show 1 + (u * sin θ / bb θ) ^ 2 = (rho θ u / bb θ) ^ 2 by
    field_simp; rw [h2]; ring, sqrt_sq (div_nonneg (rho_nonneg θ u) hb0.le)]
  field_simp

omit hv in
lemma Fu_phic : Fu u θ (phic θ u) = 0 := by
  have hb0 : 0 < bb θ := by linarith
  have hρ := bb_le_rho θ u
  have h2 := rho_sq θ u
  have hρ0 : 0 < rho θ u := by linarith
  have h1 : 1 / (2 * rho θ u) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1' : -1 ≤ 1 / (2 * rho θ u) := by
    have : 0 ≤ 1 / (2 * rho θ u) := by positivity
    linarith
  unfold Fu phic
  rw [cos_sub, sin_sub, cos_arccos h1' h1, sin_arccos, cos_arctan_eq hb, sin_arctan_eq hb]
  field_simp
  linear_combination (-1 : ℝ) * h2

lemma phic_mem : phic θ u ∈ Icc 0 (π / 2) := by
  have hb0 : 0 < bb θ := by linarith
  have hρ := bb_le_rho θ u
  have hρ0 : 0 < rho θ u := by linarith
  have hα0 : 0 ≤ arctan (u * sin θ / bb θ) := arctan_nonneg.2 (by positivity)
  have hα1 := arctan_lt_pi_div_two (u * sin θ / bb θ)
  have hβ : arccos (1 / (2 * rho θ u)) ≤ π / 2 := arccos_le_pi_div_two.2 (by positivity)
  have hαβ : arctan (u * sin θ / bb θ) ≤ arccos (1 / (2 * rho θ u)) := by
    have e : arctan (u * sin θ / bb θ) = arccos (bb θ / rho θ u) := by
      rw [← cos_arctan_eq hb, arccos_cos hα0 (by linarith [pi_pos])]
    rw [e]
    apply arccos_le_arccos
    rw [div_le_div_iff₀ (by positivity) hρ0]
    nlinarith
  unfold phic
  constructor <;> linarith
end

lemma trialSwitch_eq {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hu : 1 ≤ u) :
    trialSwitch θ u = phic θ u := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 1 / 2 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  have hv : 0 ≤ u * sin θ := by positivity
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 hu
  exact (Fu_strictAntiOn hs (by linarith) (by linarith)).injOn
    ⟨ht.1.le, by linarith [ht.2]⟩ (phic_mem hb hv) (hF.trans (Fu_phic hb).symm)


/-- The angle sum of the incoming rotation: `w = b sin φ + s u cos φ` (`= s W` in the paper). -/
def wI (θ u : ℝ) : ℝ := bb θ * sin (phic θ u) + u * sin θ * cos (phic θ u)

/-- The partial derivative of `F_u` in the hallway angle: `s cos φ + 𝖺 u sin φ`. -/
def Fθ (θ u : ℝ) : ℝ := sin θ * cos (phic θ u) - u * cos θ * sin (phic θ u)

lemma differentiableAt_phic {θ u : ℝ} (hb : 1 / 2 < bb θ) :
    DifferentiableAt ℝ (fun x => phic x u) θ := by
  have hb0 : 0 < bb θ := by linarith
  have h2 := rho_sq θ u
  have hρ := bb_le_rho θ u
  have hρ0 : 0 < rho θ u := by linarith
  have d1 : DifferentiableAt ℝ (fun x => bb x ^ 2 + (u * sin x) ^ 2) θ := by unfold bb; fun_prop
  have d2 : DifferentiableAt ℝ (fun x => rho x u) θ := d1.sqrt (by positivity)
  have d3 : DifferentiableAt ℝ (fun x => 1 / (2 * rho x u)) θ :=
    (differentiableAt_const _).div (d2.const_mul 2) (by positivity)
  have hlt : 1 / (2 * rho θ u) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgt : 0 < 1 / (2 * rho θ u) := by positivity
  have d4 : DifferentiableAt ℝ (fun x => arccos (1 / (2 * rho x u))) θ :=
    DifferentiableAt.comp (g := arccos) (f := fun x => 1 / (2 * rho x u)) θ
      (differentiableAt_arccos.2 ⟨by linarith, hlt.ne⟩) d3
  have d5 : DifferentiableAt ℝ (fun x => arctan (u * sin x / bb x)) θ := by
    apply DifferentiableAt.arctan
    apply DifferentiableAt.div (by fun_prop) (by unfold bb; fun_prop) hb0.ne'
  exact d4.sub d5

/-- **The angular derivative of the trial switch** (proof of Lemma 15.2.2): differentiating the
incoming equation `b cos φ − s u sin φ = 1/2` at fixed `u` gives `φ_θ = (s cos φ + 𝖺 u sin φ)/w`. -/
lemma hasDerivAt_phic {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hu : 0 < u) :
    HasDerivAt (fun x => phic x u) (Fθ θ u / wI θ u) θ := by
  have hbx : ∀ x ∈ Ioo (π / 2) π, 1 / 2 < bb x := fun x hx => by
    unfold bb; linarith [cos_neg' hx.1 hx.2]
  have hvx : ∀ x ∈ Ioo (π / 2) π, 0 ≤ u * sin x := fun x hx =>
    mul_nonneg hu.le (sin_pos' hx.1 hx.2).le
  have hmem : Ioo (π / 2) π ∈ 𝓝 θ := Ioo_mem_nhds hθ1 hθ2
  have hφ := (differentiableAt_phic (u := u) (hbx θ ⟨hθ1, hθ2⟩)).hasDerivAt
  set φ' := deriv (fun x => phic x u) θ
  have hbb : HasDerivAt (fun x => 1 / 2 - cos x) (sin θ) θ := by
    have := (hasDerivAt_cos θ).const_sub (1 / 2)
    simpa using this
  have hA := hbb.mul ((hasDerivAt_cos (phic θ u)).comp θ hφ)
  have hB := ((hasDerivAt_sin θ).const_mul u).mul ((hasDerivAt_sin (phic θ u)).comp θ hφ)
  have hF := (hA.sub hB).sub_const (1 / 2)
  have hF0 : HasDerivAt (fun x => Fu u x (phic x u)) 0 θ := by
    apply (hasDerivAt_const θ (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hmem] with x hx
    exact Fu_phic (hbx x hx)
  have huniq := hF0.unique (hF.congr_of_eventuallyEq (Eventually.of_forall fun x => rfl))
  have hw : 0 < wI θ u := by
    have hm := phic_mem (hbx θ ⟨hθ1, hθ2⟩) (hvx θ ⟨hθ1, hθ2⟩)
    have hs := sin_pos' hθ1 hθ2
    have h1 := sin_nonneg_of_nonneg_of_le_pi hm.1 (by linarith [hm.2, pi_pos])
    have h2 := cos_nonneg_of_mem_Icc ⟨by linarith [hm.1, pi_pos], hm.2⟩
    have h3 := sin_sq_add_cos_sq (phic θ u)
    have hv : 0 < u * sin θ := mul_pos hu hs
    have hb := hbx θ ⟨hθ1, hθ2⟩
    unfold wI
    rcases h1.lt_or_eq with h1 | h1
    · have := mul_pos (by linarith : 0 < bb θ) h1
      have := mul_nonneg hv.le h2
      linarith
    · rw [← h1] at h3
      have hc : cos (phic θ u) = 1 := by nlinarith
      rw [← h1, hc]; simpa using hv
  have : φ' = Fθ θ u / wI θ u := by
    rw [eq_div_iff hw.ne']
    unfold Fθ wI bb
    simp only [Function.comp] at huniq
    linear_combination huniq
  exact this ▸ hφ


lemma wI_pos {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hu : 0 < u) : 0 < wI θ u := by
  have hs := sin_pos' hθ1 hθ2
  have hb : 1 / 2 < bb θ := by unfold bb; linarith [cos_neg' hθ1 hθ2]
  have hv : 0 < u * sin θ := mul_pos hu hs
  have hm := phic_mem hb hv.le
  have h1 := sin_nonneg_of_nonneg_of_le_pi hm.1 (by linarith [hm.2, pi_pos])
  have h2 := cos_nonneg_of_mem_Icc ⟨by linarith [hm.1, pi_pos], hm.2⟩
  have h3 := sin_sq_add_cos_sq (phic θ u)
  unfold wI
  rcases h1.lt_or_eq with h1 | h1
  · have := mul_pos (by linarith : 0 < bb θ) h1
    have := mul_nonneg hv.le h2
    linarith
  · rw [← h1] at h3
    have hc : cos (phic θ u) = 1 := by nlinarith
    rw [← h1, hc]; simpa using hv

/-- **The first phase** (proof of Lemma 15.2.2): for `u ≥ √3` the trial switch moves at least
at rate `b/u`, `u φ_θ > b`. -/
lemma bb_mul_wI_lt {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hu0 : 0 < u) (hu : 3 ≤ u ^ 2) :
    bb θ * wI θ u < u * Fθ θ u := by
  have hs := sin_pos' hθ1 hθ2
  have hc0 := cos_neg' hθ1 hθ2
  have hb : 1 / 2 < bb θ := by unfold bb; linarith
  have hv : 0 < u * sin θ := mul_pos hu0 hs
  have hF := Fu_phic (u := u) hb
  have hw := wI_pos hθ1 hθ2 hu0
  have hCS := sin_sq_add_cos_sq (phic θ u)
  have hsc := sin_sq_add_cos_sq θ
  have hc1 := neg_one_le_cos θ
  unfold Fu at hF
  have hw2 : wI θ u ^ 2 = bb θ ^ 2 + (u * sin θ) ^ 2 - 1 / 4 := by
    unfold wI
    linear_combination (bb θ ^ 2 + (u * sin θ) ^ 2) * hCS - (bb θ * cos (phic θ u) - u * sin θ * sin (phic θ u) + 1 / 2) * hF
  have hwv : u * sin θ ≤ wI θ u := by nlinarith
  set b := bb θ with hbdef
  set c := cos θ
  set s := sin θ
  set w := wI θ u
  have key : (b ^ 2 + (u * s) ^ 2) * (u * Fθ θ u - b * w) =
      (u * s / 2) * (b + c * u ^ 2) + w * (u ^ 2 * (s ^ 2 - c * b - b * s ^ 2) - b ^ 3) := by
    simp only [Fθ, w, wI]
    linear_combination (u * s * b + u ^ 2 * c * (u * s)) * hF
  have hbc : b = 1 / 2 - c := by rw [hbdef]; rfl
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hK : 0 ≤ s ^ 2 - c * b - b * s ^ 2 + c / 2 := by
    rw [hs2, hbc]; nlinarith [mul_nonneg (by linarith : 0 ≤ -c) (sq_nonneg c)]
  have hE : 0 < u ^ 2 * (s ^ 2 - c * b - b * s ^ 2) - b ^ 3 := by
    have hK' : 0 ≤ s ^ 2 - c * b - b * s ^ 2 := by linarith
    have : 3 * (s ^ 2 - c * b - b * s ^ 2) ≤ u ^ 2 * (s ^ 2 - c * b - b * s ^ 2) :=
      mul_le_mul_of_nonneg_right hu hK'
    have hP : 0 < 3 * (s ^ 2 - c * b - b * s ^ 2) - b ^ 3 := by
      rw [hs2, hbc]; nlinarith [sq_nonneg (c + 0.6), mul_nonneg (by linarith : 0 ≤ -c) (sq_nonneg (c + 0.6))]
    linarith
  have h1 : (u * s) * (u ^ 2 * (s ^ 2 - c * b - b * s ^ 2) - b ^ 3) ≤
      w * (u ^ 2 * (s ^ 2 - c * b - b * s ^ 2) - b ^ 3) :=
    mul_le_mul_of_nonneg_right hwv hE.le
  have h2 : 0 < (b + c * u ^ 2) / 2 + (u ^ 2 * (s ^ 2 - c * b - b * s ^ 2) - b ^ 3) := by
    have : 3 * (s ^ 2 - c * b - b * s ^ 2 + c / 2) ≤ u ^ 2 * (s ^ 2 - c * b - b * s ^ 2 + c / 2) :=
      mul_le_mul_of_nonneg_right hu hK
    have hP : 0 < 3 * (s ^ 2 - c * b - b * s ^ 2 + c / 2) + b / 2 - b ^ 3 := by
      rw [hs2, hbc]; nlinarith [sq_nonneg (c + 0.736), mul_nonneg (by linarith : 0 ≤ -c) (sq_nonneg (c + 0.736))]
    nlinarith
  have h3 : 0 < (b ^ 2 + (u * s) ^ 2) * (u * Fθ θ u - b * w) := by
    rw [key]
    have := mul_pos hv h2
    linarith
  have hρ : 0 < b ^ 2 + (u * s) ^ 2 := by positivity
  have := pos_of_mul_pos_right h3 hρ.le
  linarith


/-! ## The middle phase: differentiating `s J₃(u)` in the hallway angle -/

/-- `∂θ (s / Q(z)) = ((z² − 1) − 𝖺 (z² + 1)/2) / Q(z)²`, the integrand of
`I(u) = ∂θ (s J₃(u))` in the original variable `z`. -/
def gJ (θ z : ℝ) : ℝ := ((z ^ 2 - 1) + cos θ * (z ^ 2 + 1) / 2) / Q3 θ z ^ 2

lemma hasDerivAt_sin_div_Q3 (x z : ℝ) (hQ : Q3 x z ≠ 0) :
    HasDerivAt (fun x => sin x / Q3 x z) (gJ x z) x := by
  have hQd : HasDerivAt (fun x => Q3 x z) (-sin x * (z ^ 2 - 1)) x := by
    have := ((hasDerivAt_cos x).const_mul (z ^ 2 - 1)).const_add ((1 + z ^ 2) / 2)
    refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp only; rw [Q3_eq]; ring)
  refine ((hasDerivAt_sin x).div hQd hQ).congr_deriv ?_
  unfold gJ
  congr 1
  rw [Q3_eq]
  have := sin_sq_add_cos_sq x
  linear_combination (z ^ 2 - 1) * this

/-- A uniform lower bound for `Q` near a hallway angle where `Q(u) > 0`. -/
lemma Q3_lower {θ u x z : ℝ} (hu : 1 < u) (hx : |x - θ| < Q3 θ u / (2 * (u ^ 2 - 1)))
    (hz : z ∈ Icc 1 u) : min 1 (Q3 θ u / 2) ≤ Q3 x z := by
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith
  have hcos : cos θ - Q3 θ u / (2 * (u ^ 2 - 1)) ≤ cos x := by
    have := (abs_lt.1 ((abs_cos_sub_cos_le x θ).trans_lt hx)).1
    linarith
  set ε := Q3 θ u / (2 * (u ^ 2 - 1)) with hεdef
  have hε : ε * (u ^ 2 - 1) = Q3 θ u / 2 := by rw [hεdef]; field_simp
  have eQx : Q3 x z = 1 + (z ^ 2 - 1) * (1 / 2 + cos x) := by rw [Q3_eq]; ring
  have eQθ : Q3 θ u = 1 + (u ^ 2 - 1) * (1 / 2 + cos θ) := by rw [Q3_eq]; ring
  have hz2 : 0 ≤ z ^ 2 - 1 := by nlinarith [hz.1]
  have hzu : z ^ 2 - 1 ≤ u ^ 2 - 1 := by nlinarith [hz.1, hz.2]
  rw [eQx]
  rcases le_or_gt 0 (1 / 2 + cos x) with h | h
  · have : 0 ≤ (z ^ 2 - 1) * (1 / 2 + cos x) := mul_nonneg hz2 h
    have := min_le_left (1 : ℝ) (Q3 θ u / 2)
    linarith
  · have h1 : (u ^ 2 - 1) * (1 / 2 + cos x) ≤ (z ^ 2 - 1) * (1 / 2 + cos x) :=
      mul_le_mul_of_nonpos_right hzu h.le
    have h2 : (u ^ 2 - 1) * (cos θ - ε) ≤ (u ^ 2 - 1) * cos x :=
      mul_le_mul_of_nonneg_left hcos hu2.le
    have := min_le_right (1 : ℝ) (Q3 θ u / 2)
    nlinarith


lemma sin_mul_J3 (x u : ℝ) : sin x * J3 x u = ∫ z in (1 : ℝ)..u, sin x / Q3 x z := by
  unfold J3
  rw [← intervalIntegral.integral_const_mul]
  simp only [mul_one_div]

lemma continuousOn_gJ {θ u : ℝ} (hQ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z) :
    ContinuousOn (gJ θ) (Icc 1 u) := by
  unfold gJ
  apply ContinuousOn.div (by fun_prop) (by unfold Q3; fun_prop)
  intro z hz; exact pow_ne_zero 2 (hQ z hz).ne'

/-- **Differentiation under the integral sign** (proof of Lemma 15.2.2):
`∂θ (s J₃(u)) = I(u) = ∫₁ᵘ ∂θ (s/Q)`, wherever `Q(u) > 0`. -/
lemma hasDerivAt_sJ3 {θ u : ℝ} (hu : 1 < u)
    (hQ : 0 < Q3 θ u) :
    HasDerivAt (fun x => sin x * J3 x u) (∫ z in (1 : ℝ)..u, gJ θ z) θ := by
  have hu2 : 0 < u ^ 2 - 1 := by nlinarith
  set ε := Q3 θ u / (2 * (u ^ 2 - 1)) with hεdef
  have hε : 0 < ε := by positivity
  set δ := min 1 (Q3 θ u / 2) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hlow : ∀ x ∈ Metric.ball θ ε, ∀ z ∈ Icc 1 u, δ ≤ Q3 x z := by
    intro x hx z hz
    rw [Metric.mem_ball, Real.dist_eq] at hx
    exact Q3_lower hu hx hz
  have hθb : θ ∈ Metric.ball θ ε := Metric.mem_ball_self hε
  have hQθ : ∀ z ∈ Icc 1 u, 0 < Q3 θ z := fun z hz => hδ.trans_le (hlow θ hθb z hz)
  simp_rw [sin_mul_J3]
  set N := (u ^ 2 - 1) + (u ^ 2 + 1) / 2
  have hIoc : uIoc 1 u = Ioc 1 u := uIoc_of_le hu.le
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (F := fun x z => sin x / Q3 x z) (F' := gJ)
    (bound := fun _ => N / δ ^ 2) (x₀ := θ) (a := 1) (b := u)
    (Metric.ball_mem_nhds θ hε)
    (Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      unfold Q3 bb dd; fun_prop)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hu.le]
      apply ContinuousOn.div continuousOn_const (by unfold Q3; fun_prop)
      intro z hz; exact (hQθ z hz).ne')
    (by
      apply Measurable.aestronglyMeasurable
      unfold gJ Q3 bb dd; fun_prop)
    (Eventually.of_forall fun z hz x hx => by
      rw [hIoc] at hz
      have hQx := hlow x hx z ⟨hz.1.le, hz.2⟩
      unfold gJ
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (hδ.trans_le hQx)]
      have hz1 : 0 ≤ z ^ 2 - 1 := by nlinarith [hz.1]
      have hzu : z ^ 2 ≤ u ^ 2 := by nlinarith [hz.1, hz.2]
      have hnum : |(z ^ 2 - 1) + cos x * (z ^ 2 + 1) / 2| ≤ N := by
        have hc := abs_cos_le_one x
        have : |cos x * (z ^ 2 + 1) / 2| ≤ (z ^ 2 + 1) / 2 := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < z ^ 2 + 1),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ z ^ 2 + 1)
          linarith
        calc _ ≤ |z ^ 2 - 1| + |cos x * (z ^ 2 + 1) / 2| := abs_add_le _ _
          _ ≤ N := by rw [abs_of_nonneg hz1]; simp only [N]; linarith
      have hQ2 : δ ^ 2 ≤ Q3 x z ^ 2 := pow_le_pow_left₀ hδ.le hQx 2
      calc _ ≤ N / Q3 x z ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ N / δ ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hQ2)
    intervalIntegrable_const
    (Eventually.of_forall fun z hz x hx => by
      rw [hIoc] at hz
      exact hasDerivAt_sin_div_Q3 x z (hδ.trans_le (hlow x hx z ⟨hz.1.le, hz.2⟩)).ne')
  exact key.2


/-- **The derivative of the excess time** in the hallway angle:
`∂θ H₃(θ, u) = φ_θ + I(u) − 1/2`. -/
lemma hasDerivAt_H3 {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hu : 1 < u)
    (hQ : 0 < Q3 θ u) :
    HasDerivAt (fun x => H3 x u)
      (Fθ θ u / wI θ u + (∫ z in (1 : ℝ)..u, gJ θ z) - 1 / 2) θ := by
  have h := ((hasDerivAt_phic (u := u) hθ1 hθ2 (by linarith : (0 : ℝ) < u)).add (hasDerivAt_sJ3 hu hQ)).sub
    ((hasDerivAt_id θ).div_const 2)
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hθ1 hθ2] with x hx
  simp only [H3, id, Pi.add_apply, Pi.sub_apply]
  rw [trialSwitch_eq hx.1 hx.2 hu.le]

/-! ## Lower bounds for `I(u)` -/

/-- For `z ≥ √3`, `∂θ (s/Q(z)) ≥ 1/Q(z) ≥ b/z²`: `t(z) − 𝖺 ≥ 1 − 𝖺 t(z)` and `z² ≥ b Q(z)`. -/
lemma bb_div_le_gJ {θ z : ℝ} (hc0 : cos θ ≤ 0) (hc1 : -1 ≤ cos θ) (hz : 3 ≤ z ^ 2)
    (hQ : 0 < Q3 θ z) : bb θ / z ^ 2 ≤ gJ θ z := by
  have hz0 : 0 < z ^ 2 := by linarith
  have h1 : 1 / Q3 θ z ≤ gJ θ z := by
    unfold gJ
    rw [div_le_div_iff₀ hQ (by positivity), Q3_eq]
    rw [Q3_eq] at hQ
    have : 0 ≤ (z ^ 2 - 3) / 2 * (1 - cos θ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h2 : bb θ / z ^ 2 ≤ 1 / Q3 θ z := by
    rw [div_le_div_iff₀ hz0 hQ]
    unfold bb
    rw [Q3_eq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z ^ 2 - 3) (sq_nonneg (cos θ))]
  linarith

/-- The variable `t(z) = 2 sin β(z) = 2(z² − 1)/(z² + 1)` of the proof of Lemma 15.2.2. -/
def tz (z : ℝ) : ℝ := 2 * (z ^ 2 - 1) / (z ^ 2 + 1)

/-- An antiderivative of `(t − 𝖺)/(1 − 𝖺t)²`. -/
def Gt (a t : ℝ) : ℝ := log (1 - a * t) / a ^ 2 + (1 - a ^ 2) / (a ^ 2 * (1 - a * t))

lemma hasDerivAt_Gt {a t : ℝ} (ha : a ≠ 0) (ht : 0 < 1 - a * t) :
    HasDerivAt (Gt a) ((t - a) / (1 - a * t) ^ 2) t := by
  have hl : HasDerivAt (fun t => 1 - a * t) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub 1
  have h1 := (hl.log ht.ne').div_const (a ^ 2)
  have h2 := (hl.const_mul (a ^ 2)).inv (mul_ne_zero (pow_ne_zero 2 ha) ht.ne')
  have h3 := h2.const_mul (1 - a ^ 2)
  refine (h1.add h3).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · exact Eventually.of_forall fun x => by simp [Gt, div_eq_mul_inv]
  · field_simp
    ring


lemma hasDerivAt_tz (z : ℝ) : HasDerivAt tz (8 * z / (z ^ 2 + 1) ^ 2) z := by
  have hd : (z ^ 2 + 1) ≠ 0 := by positivity
  have := (((hasDerivAt_pow 2 z).sub_const 1).const_mul 2).div ((hasDerivAt_pow 2 z).add_const 1) hd
  refine this.congr_deriv ?_
  field_simp
  push_cast
  ring

lemma one_sub_mul_tz (θ z : ℝ) : 1 - (-cos θ) * tz z = 2 * Q3 θ z / (z ^ 2 + 1) := by
  unfold tz
  rw [Q3_eq]
  field_simp
  ring

/-- `d/dz G(t(z)) = ∂θ(s/Q) · 4z/(z² + 1)`: the substitution `t = t(z)` with the weight
`1/√(4 − t²) = (z² + 1)/(4z)` removed. -/
lemma hasDerivAt_Gt_tz {θ z : ℝ} (ha : cos θ ≠ 0) (hQ : 0 < Q3 θ z) :
    HasDerivAt (fun z => Gt (-cos θ) (tz z)) (gJ θ z * (4 * z / (z ^ 2 + 1))) z := by
  have hd : (0 : ℝ) < z ^ 2 + 1 := by positivity
  have ht : 0 < 1 - (-cos θ) * tz z := by rw [one_sub_mul_tz]; positivity
  have h := (hasDerivAt_Gt (neg_ne_zero.2 ha) ht).comp z (hasDerivAt_tz z)
  refine h.congr_deriv ?_
  rw [one_sub_mul_tz]
  have e2 : tz z - (-cos θ) = 2 * ((z ^ 2 - 1) + cos θ * (z ^ 2 + 1) / 2) / (z ^ 2 + 1) := by
    unfold tz; field_simp; ring
  rw [e2]
  unfold gJ
  field_simp
  ring

lemma tz_one : tz 1 = 0 := by simp [tz]

lemma tz_sqrt3 : tz (sqrt 3) = 1 := by
  unfold tz; rw [sq_sqrt (by norm_num)]; norm_num

lemma Gt_one_sub_Gt_zero {a : ℝ} (ha : a ≠ 0) (ha1 : a < 1) :
    Gt a 1 - Gt a 0 = (log (1 - a) + a + a ^ 2) / a ^ 2 := by
  unfold Gt
  have : 1 - a ≠ 0 := by linarith
  simp only [mul_one, mul_zero, sub_zero, log_one, zero_div, zero_add]
  field_simp
  ring

/-- **The weight comparison** (proof of Lemma 15.2.2): replacing the increasing weight
`1/√(4 − t²)` by its value `1/√(4 − 𝖺²)` at the sign change `t = 𝖺` lowers the integrand. -/
lemma gJ_mul_le {θ z : ℝ} (hc0 : cos θ ≤ 0) (hc1 : -1 ≤ cos θ) (hz : 1 ≤ z) (hQ : 0 < Q3 θ z) :
    gJ θ z * (4 * z / (z ^ 2 + 1)) / sqrt (4 - cos θ ^ 2) ≤ gJ θ z := by
  set a := -cos θ with hadef
  have ha0 : 0 ≤ a := by rw [hadef]; linarith
  have ha1 : a ≤ 1 := by rw [hadef]; linarith
  set r := sqrt (4 - cos θ ^ 2) with hrdef
  have hr2 : r ^ 2 = 4 - a ^ 2 := by rw [hrdef, sq_sqrt (by nlinarith)]; ring
  have hr : 0 < r := by rw [hrdef]; apply sqrt_pos.2; nlinarith
  set q := 4 * z / (z ^ 2 + 1) with hqdef
  have hd : (0 : ℝ) < z ^ 2 + 1 := by positivity
  have hq : q * (z ^ 2 + 1) = 4 * z := by rw [hqdef]; field_simp
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  set N₀ := (z ^ 2 - 1) + cos θ * (z ^ 2 + 1) / 2 with hN₀
  have hM : 0 ≤ 2 * (z ^ 2 - 1) + a * (z ^ 2 + 1) := by
    have : 0 ≤ z ^ 2 - 1 := by nlinarith
    positivity
  have key : N₀ * (r - q) * ((r + q) * (z ^ 2 + 1) ^ 2) =
      2 * N₀ ^ 2 * (2 * (z ^ 2 - 1) + a * (z ^ 2 + 1)) := by
    have e : (r - q) * (r + q) * (z ^ 2 + 1) ^ 2 = (4 - a ^ 2) * (z ^ 2 + 1) ^ 2 - 16 * z ^ 2 := by
      have : (r - q) * (r + q) * (z ^ 2 + 1) ^ 2 = r ^ 2 * (z ^ 2 + 1) ^ 2 - (q * (z ^ 2 + 1)) ^ 2 := by
        ring
      rw [this, hr2, hq]; ring
    have : N₀ * (r - q) * ((r + q) * (z ^ 2 + 1) ^ 2) = N₀ * ((r - q) * (r + q) * (z ^ 2 + 1) ^ 2) := by
      ring
    rw [this, e, hN₀, hadef]; ring
  have hP : 0 < (r + q) * (z ^ 2 + 1) ^ 2 := by positivity
  have hpos : 0 ≤ N₀ * (r - q) := by
    have : 0 ≤ N₀ * (r - q) * ((r + q) * (z ^ 2 + 1) ^ 2) := by rw [key]; positivity
    exact nonneg_of_mul_nonneg_left this hP
  rw [div_le_iff₀ hr]
  have : gJ θ z * q ≤ gJ θ z * r := by
    unfold gJ
    rw [← hN₀]
    have := div_nonneg hpos (by positivity : (0 : ℝ) ≤ Q3 θ z ^ 2)
    rw [mul_sub, sub_div] at this
    have e1 : N₀ / Q3 θ z ^ 2 * q = N₀ * q / Q3 θ z ^ 2 := by ring
    have e2 : N₀ / Q3 θ z ^ 2 * r = N₀ * r / Q3 θ z ^ 2 := by ring
    rw [e1, e2]; linarith
  linarith


/-! ## The second moment: `J(𝖺) ≥ 1/2 − 𝖺` -/

/-- `f(𝖺) = log(1 − 𝖺) + 𝖺 + 𝖺²/2 + 𝖺³`, with `f' = 𝖺²(2 − 3𝖺)/(1 − 𝖺)`. -/
def fJ (a : ℝ) : ℝ := log (1 - a) + a + a ^ 2 / 2 + a ^ 3

lemma hasDerivAt_fJ {a : ℝ} (ha : a < 1) :
    HasDerivAt fJ (a ^ 2 * (2 - 3 * a) / (1 - a)) a := by
  have hl : HasDerivAt (fun t => 1 - t) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub 1
  have h := (((hl.log (by linarith)).add (hasDerivAt_id a)).add
    ((hasDerivAt_pow 2 a).div_const 2)).add (hasDerivAt_pow 3 a)
  refine h.congr_deriv ?_
  have : 1 - a ≠ 0 := by linarith
  field_simp
  push_cast
  ring

lemma log_five_lt : log 5 < 1.632 := by
  have h2 := log_two_lt_d9
  have : log 125 < log 128 := log_lt_log (by norm_num) (by norm_num)
  have e1 : log 125 = 3 * log 5 := by
    rw [show (125 : ℝ) = 5 ^ 3 by norm_num, log_pow]; norm_num
  have e2 : log 128 = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, log_pow]; norm_num
  rw [e1, e2] at this
  norm_num at h2 ⊢
  linarith

lemma fJ_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 4 / 5) : 0 ≤ fJ a := by
  have hcont : ContinuousOn fJ (Icc 0 (4 / 5)) := fun x hx =>
    (hasDerivAt_fJ (by linarith [hx.2])).continuousAt.continuousWithinAt
  rcases le_or_gt a (2 / 3) with h | h
  · have hm : MonotoneOn fJ (Icc 0 (2 / 3)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc le_rfl (by norm_num)))
        (fun x hx => (hasDerivAt_fJ (by rw [interior_Icc] at hx; linarith [hx.2])).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      apply div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hx.2])) (by linarith [hx.2])
    have := hm ⟨le_rfl, by norm_num⟩ ⟨ha0, h⟩ ha0
    simpa [fJ] using this
  · have hm : AntitoneOn fJ (Icc (2 / 3) (4 / 5)) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl))
        (fun x hx => (hasDerivAt_fJ (by rw [interior_Icc] at hx; linarith [hx.2])).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      apply div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hx.1])) (by linarith [hx.2])
    have := hm ⟨h.le, ha1⟩ ⟨by norm_num, le_rfl⟩ ha1
    have e : fJ (4 / 5) = -log 5 + 1.632 := by
      unfold fJ
      rw [show (1 : ℝ) - 4 / 5 = 5⁻¹ by norm_num, log_inv]
      norm_num
      ring
    have := log_five_lt
    linarith

/-- **`J(𝖺) ≥ 1/2 − 𝖺`** (proof of Lemma 15.2.2), where
`J(𝖺) = ∫₀¹ (t − 𝖺)/(1 − 𝖺t)² dt = (log(1 − 𝖺) + 𝖺 + 𝖺²)/𝖺²`, for `0 < 𝖺 ≤ 4/5`. The paper
bounds the second moment by Cauchy–Schwarz; here `log(1 − 𝖺) ≥ −𝖺 − 𝖺²/2 − 𝖺³` is used. -/
lemma half_sub_le_J {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 4 / 5) :
    1 / 2 - a ≤ (log (1 - a) + a + a ^ 2) / a ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have := fJ_nonneg ha0.le ha1
  unfold fJ at this
  nlinarith


/-! ## The two estimates at `√3` and the sign of `∂θ H₃` -/

lemma one_lt_sqrt3 : 1 < sqrt 3 := by
  rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **The lower bound for `I(u)`** (proof of Lemma 15.2.2): for `u ≥ √3`,
`I(u) ≥ I(√3) + b/√3 − b/u` (`I(u) + b/u` increases) and `I(√3) ≥ J(𝖺)/√(4 − 𝖺²) ≥
(1 − b)/√(4 − 𝖺²)`. -/
lemma integral_gJ_ge {θ u : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hc : -(4 / 5) ≤ cos θ)
    (hu : sqrt 3 ≤ u) (hQ : 0 < Q3 θ u) :
    bb θ / sqrt 3 - bb θ / u + (1 / 2 + cos θ) / sqrt (4 - cos θ ^ 2) ≤
      ∫ z in (1 : ℝ)..u, gJ θ z := by
  have hc0 := cos_neg' hθ1 hθ2
  have hc1 := neg_one_le_cos θ
  have hb := bb_pos hθ1 hθ2
  have h3 := one_lt_sqrt3
  have h3sq : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hQz : ∀ z ∈ Icc 1 u, 0 < Q3 θ z := fun z hz => Q3_pos_of_le hQ hz.1 hz.2 hb
  have hcont := continuousOn_gJ hQz
  have hint : ∀ x y, x ∈ Icc 1 u → y ∈ Icc 1 u →
      IntervalIntegrable (gJ θ) MeasureTheory.volume x y := fun x y hx hy =>
    (hcont.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have h1m : (1 : ℝ) ∈ Icc 1 u := ⟨le_rfl, by linarith⟩
  have h3m : sqrt 3 ∈ Icc 1 u := ⟨h3.le, hu⟩
  have hum : u ∈ Icc 1 u := ⟨by linarith, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ h1m h3m) (hint _ _ h3m hum)]
  -- `∫_{√3}^u gJ ≥ b/√3 − b/u`
  have hA : bb θ / sqrt 3 - bb θ / u ≤ ∫ z in sqrt 3..u, gJ θ z := by
    have hder : ∀ z ∈ uIcc (sqrt 3) u, HasDerivAt (fun z => -bb θ / z) (bb θ / z ^ 2) z := by
      intro z hz
      rw [uIcc_of_le hu] at hz
      have hz0 : z ≠ 0 := by linarith [hz.1]
      have := (hasDerivAt_inv hz0).const_mul (-bb θ)
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [div_eq_mul_inv])
    have hbint : IntervalIntegrable (fun z => bb θ / z ^ 2) MeasureTheory.volume (sqrt 3) u := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro z hz; rw [uIcc_of_le hu] at hz
      exact pow_ne_zero 2 (by linarith [hz.1])
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hbint
    have hmono := intervalIntegral.integral_mono_on hu hbint (hint _ _ h3m hum)
      (fun z hz => bb_div_le_gJ hc0.le hc1 (by nlinarith [hz.1]) (hQz z ⟨h3.le.trans hz.1, hz.2⟩))
    rw [e, neg_div, neg_div] at hmono
    linarith
  -- `∫₁^{√3} gJ ≥ J(𝖺)/√(4 − 𝖺²) ≥ (1/2 − 𝖺)/√(4 − 𝖺²)`
  have hB : (1 / 2 + cos θ) / sqrt (4 - cos θ ^ 2) ≤ ∫ z in (1 : ℝ)..sqrt 3, gJ θ z := by
    set r := sqrt (4 - cos θ ^ 2)
    have hr : 0 < r := sqrt_pos.2 (by nlinarith)
    have hQ3 : ∀ z ∈ Icc 1 (sqrt 3), 0 < Q3 θ z := fun z hz => hQz z ⟨hz.1, hz.2.trans hu⟩
    have hder : ∀ z ∈ uIcc 1 (sqrt 3), HasDerivAt (fun z => Gt (-cos θ) (tz z))
        (gJ θ z * (4 * z / (z ^ 2 + 1))) z := by
      intro z hz
      rw [uIcc_of_le h3.le] at hz
      exact hasDerivAt_Gt_tz hc0.ne (hQ3 z hz)
    have hcont' : ContinuousOn (fun z => gJ θ z * (4 * z / (z ^ 2 + 1))) (Icc 1 (sqrt 3)) :=
      (hcont.mono (Icc_subset_Icc le_rfl hu)).mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) (fun z _ => by positivity))
    have hkint : IntervalIntegrable (fun z => gJ θ z * (4 * z / (z ^ 2 + 1)))
        MeasureTheory.volume 1 (sqrt 3) := by
      apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le h3.le]
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hkint
    rw [tz_one, tz_sqrt3, Gt_one_sub_Gt_zero (neg_ne_zero.2 hc0.ne) (by linarith)] at e
    have hmono := intervalIntegral.integral_mono_on h3.le (hkint.div_const r) (hint _ _ h1m h3m)
      (fun z hz => gJ_mul_le hc0.le hc1 hz.1 (hQ3 z hz))
    rw [intervalIntegral.integral_div, e] at hmono
    have hJ := half_sub_le_J (a := -cos θ) (by linarith) (by linarith)
    have : (1 / 2 + cos θ) / r ≤ (log (1 - -cos θ) + -cos θ + (-cos θ) ^ 2) / (-cos θ) ^ 2 / r :=
      div_le_div_of_nonneg_right (by linarith) hr.le
    linarith
  linarith

/-- **Lemma 15.2.2** (variation of the matching time), derivative form:
`∂θ H₃(θ, u) > 0` for `0 < 𝖺 ≤ 4/5` (i.e. `π/2 < θ ≤ Θ(4/5) = θR`), `u ≥ √3` and `Q(u) > 0`. -/
theorem lemma_15_2_2 {θ u : ℝ} (hθ1 : π / 2 < θ) (hθR : θ ≤ θR) (hu : sqrt 3 ≤ u)
    (hQ : 0 < Q3 θ u) :
    HasDerivAt (fun x => H3 x u) (Fθ θ u / wI θ u + (∫ z in (1 : ℝ)..u, gJ θ z) - 1 / 2) θ ∧
      0 < Fθ θ u / wI θ u + (∫ z in (1 : ℝ)..u, gJ θ z) - 1 / 2 := by
  obtain ⟨-, hR2⟩ := θR_obtuse
  have hθ2 : θ < π := hθR.trans_lt hR2
  have h3 := one_lt_sqrt3
  have hu1 : 1 < u := h3.trans_le hu
  have hu0 : 0 < u := by linarith
  have h3sq : sqrt 3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hu3 : 3 ≤ u ^ 2 := by nlinarith
  refine ⟨hasDerivAt_H3 hθ1 hθ2 hu1 hQ, ?_⟩
  have hc : -(4 / 5) ≤ cos θ := by
    rw [← cos_θR]; exact cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) hR2.le hθR
  have hc0 := cos_neg' hθ1 hθ2
  have hb := bb_pos hθ1 hθ2
  have hw := wI_pos hθ1 hθ2 hu0
  have hφ : bb θ / u < Fθ θ u / wI θ u := by
    rw [div_lt_div_iff₀ hu0 hw]; linarith [bb_mul_wI_lt hθ1 hθ2 hu0 hu3]
  have hI := integral_gJ_ge hθ1 hθ2 hc hu hQ
  set r := sqrt (4 - cos θ ^ 2)
  have hr2 : r ^ 2 = 4 - cos θ ^ 2 := sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr3 : sqrt 3 ≤ r := sqrt_le_sqrt (by nlinarith)
  have hr4 : r ≤ 2 := by nlinarith
  have hr : 0 < r := by linarith
  have h3pos : 0 < sqrt 3 := by linarith
  have k1 : bb θ / r ≤ bb θ / sqrt 3 := div_le_div_of_nonneg_left hb.le h3pos hr3
  have k2 : 1 / 2 ≤ 1 / r := by rw [div_le_div_iff₀ (by norm_num) hr]; linarith
  have k3 : bb θ / r + (1 / 2 + cos θ) / r = 1 / r := by
    rw [← add_div]; unfold bb; ring_nf
  linarith

/-- **Lemma 15.2.2** in integrated form: for `u ≥ √3`, `H₃(·, u)` is strictly increasing on
the angles `π/2 < θ ≤ Θ(4/5)` with `Q(u) > 0`. -/
theorem H3_strictMonoOn {u : ℝ} (hu : sqrt 3 ≤ u) :
    StrictMonoOn (fun θ => H3 θ u) {θ | θ ∈ Ioc (π / 2) θR ∧ 0 < Q3 θ u} := by
  obtain ⟨-, hR2⟩ := θR_obtuse
  have h3 := one_lt_sqrt3
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hconv : Convex ℝ {θ | θ ∈ Ioc (π / 2) θR ∧ 0 < Q3 θ u} := by
    apply Set.OrdConnected.convex
    refine ⟨fun x hx y hy z hz => ⟨⟨hx.1.1.trans_le hz.1, hz.2.trans hy.1.2⟩, ?_⟩⟩
    have hcos : cos y ≤ cos z :=
      cos_le_cos_of_nonneg_of_le_pi (by linarith [hx.1.1, hz.1, pi_pos])
        (hy.1.2.trans hR2.le) hz.2
    have := hy.2
    rw [Q3_eq] at this ⊢
    nlinarith
  apply strictMonoOn_of_deriv_pos hconv
  · intro θ hθ
    exact (lemma_15_2_2 hθ.1.1 hθ.1.2 hu hθ.2).1.continuousAt.continuousWithinAt
  · intro θ hθ
    have hθ' := interior_subset hθ
    obtain ⟨hd, hpos⟩ := lemma_15_2_2 hθ'.1.1 hθ'.1.2 hu hθ'.2
    rw [hd.deriv]; exact hpos

/-- **Lemma 15.2.2**, the obligation `ThreeTimeAngle` of `Theta3/Speed.lean`. -/
theorem threeTimeAngle : ThreeTimeAngle := by
  intro u hu
  refine (H3_strictMonoOn hu).mono ?_
  intro θ hθ
  obtain ⟨h1, -, -, -⟩ := mem_range_bounds hθ.1
  exact ⟨⟨h1, hθ.1.2⟩, hθ.2⟩

/-- **Theorem 13.6.1(b)**: the matched speed `U = 1 + G₁` is strictly decreasing on `I₃`. -/
theorem Uspeed_strictAntiOn_uncond : StrictAntiOn Uspeed threePhaseRange :=
  Uspeed_strictAntiOn threeTimeAngle

theorem matchedSpeedAntitone_uncond : MatchedSpeedAntitone := matchedSpeedAntitone threeTimeAngle

/-- **Theorem 13.6.1(c)**: `λs² − 1` has exactly one zero `θ₃` in `I₃`. -/
theorem theta3_existsUnique_uncond : ∃! x, Theta3Spec x := theta3_existsUnique' threeTimeAngle

/-- **Theorem 13.6.1(c)**, signs: `λs² − 1 > 0` before `θ₃` and `< 0` after it, on `I₃`. -/
theorem m₃_strictAntiOn_uncond : StrictAntiOn m₃ threePhaseRange :=
  m₃_strictAntiOn matchedSpeedAntitone_uncond

end L1522
end Theta3
end AngledSofa
