import SofaProof.FivePhase.BoundaryGap
import SofaProof.FivePhase.Crossing

/-!
# The sign at the boundary (Section A.3)

`BoundarySign θ`: where `T = 0` meets the edge `φ + ψ = θ / 2` of the phase triangle,
`N > 0`.  We follow "The sign at the boundary" in Section A.3.  Put `L = θ - σ = θ / 2`
(`σ = φ + ψ`), let `z(y) = F'(θ - φ - y)` be the rate of decrease of the reflected arm on
`[0, L]`, `u = F(φ)` and `V = F(ψ)`.

* The arm bounds: `F' ≥ 1` on phases II–III and `s F' = c F + (1 + F(θ - x)) / 2` on phase IV
  give `z ≥ min {1, (1 + u + y) / 2}`, `V ≥ u + ψ - φ` and `F(θ - φ) ≥ u + 3θ/4 - φ`.
* The continuity equation (P), `d sin χ = s F(χ) sin φ + cos χ + (1 - cos φ) / 2`, gives first
  `u ≥ c + φ`, hence `F(χ) ≥ c + 3θ/4 > 1`, and then `u ≥ c + 2φ`; so `V ≥ c + θ - L`.
* If `N ≤ 0`, integrating the moments of `T = 0` by parts gives, with `ξ = -s N / (1 - cos L)`,
  `1 - V = ∫ (1 - W_L) z + ξ` and `∫ K_L z = d + c N + ξ sin L ≤ u + ξ`; the lemma "Endpoint
  gap from the two moments" (`endpoint_gap`) then gives `V < c + θ - L`, a contradiction.
-/

noncomputable section

namespace AngledSofa.FivePhase

open MeasureTheory Real intervalIntegral Set

/-! ## The arm on phase IV -/

/-- `s F` on phase IV, for the offset `d`. -/
def armIV (θ φ ψ d x : ℝ) : ℝ := d * Bcoef θ φ ψ x + Ccoef θ φ ψ x

/-- The derivative of `s F` on phase IV. -/
def armIVd (θ φ ψ d x : ℝ) : ℝ :=
  cos θ / sin θ * armIV θ φ ψ d x + midArm θ φ d (θ - x) / (2 * sin θ) + 1 / 2

theorem hasDerivAt_armIV (θ φ ψ d x : ℝ) :
    HasDerivAt (armIV θ φ ψ d) (armIVd θ φ ψ d x) x := by
  have hB := hasDerivAt_linODE (cos θ / sin θ)
    (r := fun x => exp (cos θ / sin θ * (θ - x - φ)) / (2 * sin θ)) (by fun_prop)
    (θ - ψ) (exp (cos θ / sin θ * (θ - ψ - φ))) x
  have hC := hasDerivAt_linODE (cos θ / sin θ)
    (r := fun x => F0 θ φ (θ - x) / (2 * sin θ) + 1 / 2)
    (by have := continuous_F0 θ φ; fun_prop) (θ - ψ) (F0 θ φ (θ - ψ)) x
  have := (hB.const_mul d).add hC
  unfold armIV armIVd
  refine this.congr_deriv ?_
  simp only [armIV, Bcoef, Ccoef, midArm]
  ring

theorem continuous_armIV (θ φ ψ d : ℝ) : Continuous (armIV θ φ ψ d) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_armIV θ φ ψ d x).continuousAt

theorem continuous_armIVd (θ φ ψ d : ℝ) : Continuous (armIVd θ φ ψ d) := by
  have := continuous_armIV θ φ ψ d
  have := continuous_midArm θ φ d
  unfold armIVd; fun_prop

theorem armIV_junction (θ φ ψ d : ℝ) : armIV θ φ ψ d (θ - ψ) = midArm θ φ d (θ - ψ) := by
  rw [armIV, Bcoef, Ccoef, linODE_self, linODE_self, midArm]; ring

theorem Fx_eq_armIV {θ φ ψ d x : ℝ} (hx : θ - ψ ≤ x) :
    Fx θ φ ψ d x = armIV θ φ ψ d x / sin θ := Fx_of_ge hx

/-! ## Pointwise bounds -/

section Bounds

variable {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2)
include hθ₀ hθ

theorem trig_basics : 0 < sin θ ∧ sin θ ≤ 1 ∧ 0 ≤ cos θ ∧ 0 ≤ cos θ / sin θ := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hθ
  exact ⟨hs, sin_le_one θ, hc, div_nonneg hc hs.le⟩

theorem F0_ge {φ t : ℝ} (ht : φ ≤ t) : t - φ ≤ F0 θ φ t := by
  obtain ⟨-, -, -, hk⟩ := trig_basics hθ₀ hθ
  have hmono : MonotoneOn (fun t => F0 θ φ t - (t - φ)) (Ici φ) := by
    have hder : ∀ x, HasDerivAt (fun t => F0 θ φ t - (t - φ))
        (cos θ / sin θ * F0 θ φ x + 1 - 1) x := fun x =>
      (hasDerivAt_F0 θ φ x).sub ((hasDerivAt_id' x).sub_const φ)
    refine monotoneOn_of_deriv_nonneg (convex_Ici φ)
      (continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt).continuousOn
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hder x).deriv]
    have := F0_nonneg (θ := θ) (le_of_lt (mem_Ioi.mp hx))
    have := mul_nonneg hk this
    linarith
  have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [F0_self, sub_self] at this
  linarith

theorem midArm_ge {φ d t : ℝ} (hd : 0 ≤ d) (ht : φ ≤ t) : d + (t - φ) ≤ midArm θ φ d t := by
  obtain ⟨-, -, -, hk⟩ := trig_basics hθ₀ hθ
  rw [midArm]
  have h1 : 1 ≤ exp (cos θ / sin θ * (t - φ)) :=
    one_le_exp (mul_nonneg hk (by linarith))
  have := mul_le_mul_of_nonneg_right h1 hd
  have := F0_ge hθ₀ hθ ht
  linarith

/-- `F(t) ≥ u + (t - φ)` on phases II–III, with `u = d / s`. -/
theorem midArm_div_ge {φ d t : ℝ} (hd : 0 ≤ d) (ht : φ ≤ t) :
    d / sin θ + (t - φ) ≤ midArm θ φ d t / sin θ := by
  obtain ⟨hs, hs1, -, -⟩ := trig_basics hθ₀ hθ
  have h := midArm_ge hθ₀ hθ hd ht
  have : t - φ ≤ (t - φ) / sin θ := by
    rw [le_div_iff₀ hs]; nlinarith
  have e : (d + (t - φ)) / sin θ = d / sin θ + (t - φ) / sin θ := by ring
  have := div_le_div_of_nonneg_right h hs.le
  linarith

theorem armIV_nonneg {φ ψ d x : ℝ} (hd : 0 ≤ d) (hφψ : φ ≤ θ - ψ) (h₁ : θ - ψ ≤ x)
    (h₂ : x ≤ θ - φ) : 0 ≤ armIV θ φ ψ d x := by
  obtain ⟨hs, -, -, -⟩ := trig_basics hθ₀ hθ
  have hB : 0 ≤ Bcoef θ φ ψ x :=
    linODE_nonneg h₁ (exp_pos _).le fun _ _ => by positivity
  have hC : 0 ≤ Ccoef θ φ ψ x := by
    refine linODE_nonneg h₁ (F0_nonneg hφψ) fun y hy => ?_
    have := F0_nonneg (θ := θ) (φ := φ) (t := θ - y) (by linarith [hy.2])
    positivity
  rw [armIV]; positivity

/-- On phases II–III, `F' = (c F + 1) / s ≥ 1`. -/
theorem midArm_deriv_ge {φ d x : ℝ} (hd : 0 ≤ d) (hx : φ ≤ x) :
    1 ≤ (cos θ / sin θ * midArm θ φ d x + 1) / sin θ := by
  obtain ⟨hs, hs1, -, hk⟩ := trig_basics hθ₀ hθ
  have := mul_nonneg hk (midArm_nonneg (θ := θ) hd hx)
  rw [le_div_iff₀ hs]; linarith

/-- On phase IV, `F' ≥ (1 + F(θ - x)) / 2 ≥ (1 + u + (θ - φ - x)) / 2`. -/
theorem armIVd_ge {φ ψ d x : ℝ} (hd : 0 ≤ d) (hφψ : φ ≤ θ - ψ) (h₁ : θ - ψ ≤ x)
    (h₂ : x ≤ θ - φ) :
    (1 + d / sin θ + (θ - φ - x)) / 2 ≤ armIVd θ φ ψ d x / sin θ := by
  obtain ⟨hs, hs1, -, hk⟩ := trig_basics hθ₀ hθ
  have hA := mul_nonneg hk (armIV_nonneg hθ₀ hθ hd hφψ h₁ h₂)
  have hm := midArm_div_ge hθ₀ hθ (φ := φ) hd (t := θ - x) (by linarith)
  have hpos : 0 ≤ midArm θ φ d (θ - x) := midArm_nonneg hd (by linarith)
  have e : midArm θ φ d (θ - x) / (2 * sin θ) = midArm θ φ d (θ - x) / sin θ / 2 := by
    field_simp
  have h3 : (1 + d / sin θ + (θ - φ - x)) / 2 ≤ armIVd θ φ ψ d x := by
    rw [armIVd, e]
    have : θ - x - φ = θ - φ - x := by ring
    rw [this] at hm
    linarith
  have h4 : 0 ≤ armIVd θ φ ψ d x := by
    have : 0 ≤ (1 + d / sin θ + (θ - φ - x)) / 2 := by
      have := div_nonneg hd hs.le
      linarith
    linarith
  calc (1 + d / sin θ + (θ - φ - x)) / 2 ≤ armIVd θ φ ψ d x := h3
    _ ≤ armIVd θ φ ψ d x / sin θ := by
      rw [le_div_iff₀ hs]; nlinarith

/-- `c + 3θ/4 > 1` for `0 < θ ≤ π / 2`. -/
theorem cos_add_three_quarters_gt_one : 1 < cos θ + 3 * θ / 4 := by
  obtain ⟨-, -, hc, -⟩ := trig_basics hθ₀ hθ
  rcases lt_or_ge θ (3 / 2) with h | h
  · have := one_sub_sq_div_two_le_cos (x := θ)
    nlinarith
  · linarith

end Bounds

/-! ## Integration by parts -/

theorem integral_congr_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioc a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x :=
  intervalIntegral.integral_congr_ae
    (Filter.Eventually.of_forall fun x hx => h x (by rwa [uIoc_of_le hab] at hx))

theorem ibp_sin {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (Θ a b : ℝ) :
    ∫ x in a..b, (u x - 1) * sin (Θ - x) =
      (u b - 1) * cos (Θ - b) - (u a - 1) * cos (Θ - a) - ∫ x in a..b, u' x * cos (Θ - x) := by
  have hv : ∀ x, HasDerivAt (fun x => cos (Θ - x)) (sin (Θ - x)) x := fun x => by
    have := (hasDerivAt_cos (Θ - x)).comp x ((hasDerivAt_id' x).const_sub Θ)
    exact this.congr_deriv (by simp)
  have := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := fun x => u x - 1)
    (v := fun x => cos (Θ - x)) (fun x _ => (hu x).sub_const 1) (fun x _ => hv x)
    (hu'.intervalIntegrable _ _) ((by fun_prop : Continuous fun x => sin (Θ - x)).intervalIntegrable _ _)
  exact this

theorem ibp_cos {u u' : ℝ → ℝ} (hu : ∀ x, HasDerivAt u (u' x) x) (hu' : Continuous u')
    (Θ a b : ℝ) :
    ∫ x in a..b, (u x - 1) * cos (Θ - x) =
      -((u b - 1) * sin (Θ - b)) + (u a - 1) * sin (Θ - a) +
        ∫ x in a..b, u' x * sin (Θ - x) := by
  have hv : ∀ x, HasDerivAt (fun x => -sin (Θ - x)) (cos (Θ - x)) x := fun x => by
    have := ((hasDerivAt_sin (Θ - x)).comp x ((hasDerivAt_id' x).const_sub Θ)).neg
    exact this.congr_deriv (by simp)
  have := integral_mul_deriv_eq_deriv_mul (a := a) (b := b) (u := fun x => u x - 1)
    (v := fun x => -sin (Θ - x)) (fun x _ => (hu x).sub_const 1) (fun x _ => hv x)
    (hu'.intervalIntegrable _ _) ((by fun_prop : Continuous fun x => cos (Θ - x)).intervalIntegrable _ _)
  rw [this]
  have e : ∫ x in a..b, u' x * -sin (Θ - x) = -∫ x in a..b, u' x * sin (Θ - x) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext x; ring
  rw [e]; ring

/-- `c N + s T = ∫ (F - 1) cos (χ - x) - d`. -/
theorem cN_add_sT (θ φ ψ : ℝ) :
    cos θ * Nres θ φ ψ + sin θ * Tres θ φ ψ =
      (∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * cos (θ - φ - x)) - dOf θ φ ψ := by
  have hF := continuous_Fx θ φ ψ (dOf θ φ ψ)
  rw [Tres, Nres, mul_sub, mul_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have e : (∫ x in ψ..θ - φ, cos θ * ((Fx θ φ ψ (dOf θ φ ψ) x - 1) * cos (x + φ))) +
      ∫ x in ψ..θ - φ, sin θ * ((Fx θ φ ψ (dOf θ φ ψ) x - 1) * sin (x + φ)) =
      ∫ x in ψ..θ - φ, (Fx θ φ ψ (dOf θ φ ψ) x - 1) * cos (θ - φ - x) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : cos (θ - φ - x) = cos θ * cos (x + φ) + sin θ * sin (x + φ) := by
      rw [← cos_sub]; ring_nf
    simp only [this]
    ring
  linear_combination e - dOf θ φ ψ * sin_sq_add_cos_sq θ

/-- The starting height from the continuity equation (P): if
`d sin χ = s v sin φ + cos χ + (1 - cos φ) / 2` with `v ≥ w ≥ 0`, then `u = d / s ≥ c + (1 + w) φ`. -/
theorem u_lower {s c d v w φ sχ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcφ : 0 < cos φ) (hsφ : 0 < sin φ) (htan : φ * cos φ ≤ sin φ) (hsχ : sχ ≤ cos φ)
    (hP : d * sχ = s * v * sin φ + (c * cos φ + s * sin φ) + (1 - cos φ) / 2)
    (hw : 0 ≤ w) (hwv : w ≤ v) : c + (1 + w) * φ ≤ d / s := by
  have h0 := mul_le_mul_of_nonneg_left hsχ hd
  have h1 := mul_le_mul_of_nonneg_left hwv (mul_nonneg hs.le hsφ.le)
  have h2 := cos_le_one φ
  have h3 := mul_le_mul_of_nonneg_left htan (mul_nonneg hs.le (by linarith : (0 : ℝ) ≤ 1 + w))
  have h4 : (c + s * (1 + w) * φ) * cos φ ≤ d * cos φ := by
    linarith
  have h5 : c + s * (1 + w) * φ ≤ d := le_of_mul_le_mul_right h4 hcφ
  have h6 : c ≤ c / s := by rw [le_div_iff₀ hs]; nlinarith
  have h7 : (c + s * (1 + w) * φ) / s = c / s + (1 + w) * φ := by field_simp
  have := div_le_div_of_nonneg_right h5 hs.le
  linarith

/-! ## The sign at the boundary -/

/-- **The sign at the boundary** (Section A.3): where `T = 0` meets `φ + ψ = θ / 2`, `N > 0`. -/
theorem boundarySign {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ ≤ π / 2) : BoundarySign θ := by
  intro φ ψ hφ hφψ hσ hT
  by_contra hN
  push Not at hN
  obtain ⟨hs, hs1, hc, hk⟩ := trig_basics hθ₀ hθ
  have tri : Tri θ φ ψ := ⟨hθ₀, hθ, hφ, hφψ, by linarith⟩
  have hd : 0 ≤ dOf θ φ ψ := tri.hd.le
  set d := dOf θ φ ψ with hd_def
  have hj : ψ ≤ θ - ψ := by linarith
  have hjχ : θ - ψ ≤ θ - φ := by linarith
  have hφj : φ ≤ θ - ψ := by linarith
  have hω : θ - φ - ψ = θ / 2 := by linarith
  have hL₀ : 0 < θ / 2 := by linarith
  have hLπ : θ / 2 ≤ π / 4 := by linarith
  -- the two smooth pieces of the arm and their derivatives
  set FII : ℝ → ℝ := fun x => midArm θ φ d x / sin θ with hFII_def
  set FIId : ℝ → ℝ := fun x => (cos θ / sin θ * midArm θ φ d x + 1) / sin θ with hFIId_def
  set FIV : ℝ → ℝ := fun x => armIV θ φ ψ d x / sin θ with hFIV_def
  set FIVd : ℝ → ℝ := fun x => armIVd θ φ ψ d x / sin θ with hFIVd_def
  have hFII : ∀ x, HasDerivAt FII (FIId x) x := fun x =>
    (hasDerivAt_midArm θ φ d x).div_const _
  have hFIV : ∀ x, HasDerivAt FIV (FIVd x) x := fun x =>
    (hasDerivAt_armIV θ φ ψ d x).div_const _
  have hcFIId : Continuous FIId := by
    have := continuous_midArm θ φ d; simp only [hFIId_def]; fun_prop
  have hcFIVd : Continuous FIVd := by
    have := continuous_armIVd θ φ ψ d; simp only [hFIVd_def]; fun_prop
  have hjunc : FII (θ - ψ) = FIV (θ - ψ) := by
    simp only [hFII_def, hFIV_def, armIV_junction]
  have hFx := continuous_Fx θ φ ψ d
  -- splitting a moment of `F - 1` at the junction
  have hsplit : ∀ g : ℝ → ℝ, Continuous g →
      ∫ x in ψ..θ - φ, (Fx θ φ ψ d x - 1) * g x =
        (∫ x in ψ..θ - ψ, (FII x - 1) * g x) + ∫ x in θ - ψ..θ - φ, (FIV x - 1) * g x := by
    intro g hg
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ - ψ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hj] at hx
      simp only [Fx_of_le hx.2, hFII_def]
    · refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hjχ] at hx
      simp only [Fx_eq_armIV hx.1, hFIV_def]
  -- the derivative of `F`, glued
  set Z : ℝ → ℝ := fun x => if x ≤ θ - ψ then FIId x else FIVd x with hZ_def
  have hZsplit : ∀ G : ℝ → ℝ, Continuous G →
      IntervalIntegrable (fun x => Z x * G x) volume ψ (θ - φ) ∧
      ∫ x in ψ..θ - φ, Z x * G x =
        (∫ x in ψ..θ - ψ, FIId x * G x) + ∫ x in θ - ψ..θ - φ, FIVd x * G x := by
    intro G hG
    have e1 : EqOn (fun x => FIId x * G x) (fun x => Z x * G x) (uIoc ψ (θ - ψ)) := by
      intro x hx
      rw [uIoc_of_le hj] at hx
      simp only [hZ_def, if_pos hx.2]
    have e2 : EqOn (fun x => FIVd x * G x) (fun x => Z x * G x) (uIoc (θ - ψ) (θ - φ)) := by
      intro x hx
      rw [uIoc_of_le hjχ] at hx
      simp only [hZ_def, if_neg (not_le.mpr hx.1)]
    have i1 : IntervalIntegrable (fun x => Z x * G x) volume ψ (θ - ψ) :=
      IntervalIntegrable.congr e1 ((hcFIId.mul hG).intervalIntegrable _ _)
    have i2 : IntervalIntegrable (fun x => Z x * G x) volume (θ - ψ) (θ - φ) :=
      IntervalIntegrable.congr e2 ((hcFIVd.mul hG).intervalIntegrable _ _)
    refine ⟨i1.trans i2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    congr 1
    · exact (integral_congr_Ioc hj fun x hx => (e1 (by rwa [uIoc_of_le hj]))).symm
    · exact (integral_congr_Ioc hjχ fun x hx => (e2 (by rwa [uIoc_of_le hjχ]))).symm
  -- reflection to `[0, L]`
  set z : ℝ → ℝ := fun y => Z (θ - φ - y) with hz_def
  have hrefl : ∀ G : ℝ → ℝ, Continuous G →
      IntervalIntegrable (fun y => z y * G y) volume 0 (θ / 2) ∧
      ∫ y in (0 : ℝ)..θ / 2, z y * G y =
        (∫ x in ψ..θ - ψ, FIId x * G (θ - φ - x)) +
          ∫ x in θ - ψ..θ - φ, FIVd x * G (θ - φ - x) := by
    intro G hG
    obtain ⟨hi, he⟩ := hZsplit (fun x => G (θ - φ - x)) (by fun_prop)
    have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := θ / 2)
      (fun x => Z x * G (θ - φ - x)) (θ - φ)
    simp only [sub_sub_cancel, sub_zero, show θ - φ - θ / 2 = ψ by linarith] at hsub
    refine ⟨?_, by rw [← he]; exact hsub⟩
    have := hi.comp_sub_left (θ - φ)
    simp only [sub_sub_cancel, sub_self, show θ - φ - ψ = θ / 2 by linarith] at this
    exact this.symm
  obtain ⟨iC, eC⟩ := hrefl cos continuous_cos
  obtain ⟨iS, eS⟩ := hrefl sin continuous_sin
  obtain ⟨i1, e1⟩ := hrefl (fun _ => 1) continuous_const
  simp only [mul_one] at i1 e1
  set Ic := ∫ y in (0 : ℝ)..θ / 2, z y * cos y
  set Is := ∫ y in (0 : ℝ)..θ / 2, z y * sin y
  set I1 := ∫ y in (0 : ℝ)..θ / 2, z y
  set V := FII ψ with hV_def
  set v := FIV (θ - φ) with hv_def
  -- the three moment identities
  have hE1 : sin θ * Nres θ φ ψ = (v - 1) - (V - 1) * cos (θ / 2) - Ic := by
    have h := cT_sub_sN θ φ ψ
    rw [hT, mul_zero, zero_sub, hsplit _ (by fun_prop), ibp_sin hFII hcFIId,
      ibp_sin hFIV hcFIVd] at h
    rw [hjunc, hω, sub_self, cos_zero] at h
    linarith [eC]
  have hE2 : cos θ * Nres θ φ ψ + d = (V - 1) * sin (θ / 2) + Is := by
    have h := cN_add_sT θ φ ψ
    rw [hT, mul_zero, add_zero, hsplit _ (by fun_prop), ibp_cos hFII hcFIId,
      ibp_cos hFIV hcFIVd] at h
    rw [hjunc, hω, sub_self, sin_zero] at h
    linarith [eS]
  have hE3 : v - V = I1 := by
    rw [e1, integral_eq_sub_of_hasDerivAt (fun x _ => hFII x) (hcFIId.intervalIntegrable _ _),
      integral_eq_sub_of_hasDerivAt (fun x _ => hFIV x) (hcFIVd.intervalIntegrable _ _), hjunc]
    ring
  -- bounds on the arm
  set u := d / sin θ with hu_def
  have hu0 : 0 ≤ u := div_nonneg hd hs.le
  have hVu : u + (ψ - φ) ≤ V := midArm_div_ge hθ₀ hθ hd hφψ.le
  have hFIVd_half : ∀ x ∈ Icc (θ - ψ) (θ - φ), 1 / 2 ≤ FIVd x := fun x hx => by
    have := armIVd_ge hθ₀ hθ (ψ := ψ) hd hφj hx.1 hx.2
    simp only [hFIVd_def]
    linarith [hx.2]
  have hvj : FIV (θ - ψ) + (ψ - φ) / 2 ≤ v := by
    have hint := intervalIntegral.integral_mono_on (μ := volume) hjχ
      (f := fun _ => (1 : ℝ) / 2) intervalIntegrable_const (hcFIVd.intervalIntegrable _ _)
      hFIVd_half
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hFIV x) (hcFIVd.intervalIntegrable _ _)] at hint
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hint
    linarith
  have hju : u + (θ - ψ - φ) ≤ FIV (θ - ψ) := by
    rw [← hjunc]; exact midArm_div_ge hθ₀ hθ hd hφj
  have hv0 : 0 ≤ v := div_nonneg (armIV_nonneg hθ₀ hθ hd hφj hjχ le_rfl) hs.le
  -- the continuity equation (P)
  have hm := tri.hslope
  have hP : d * sin (θ - φ) =
      sin θ * v * sin φ + cos (θ - φ) + (1 - cos φ) / 2 := by
    have h1 : d * (sin (θ - φ) - Bcoef θ φ ψ (θ - φ) * sin φ) =
        Ccoef θ φ ψ (θ - φ) * sin φ + cos (θ - φ) + (1 - cos φ) / 2 := by
      rw [hd_def, dOf, div_mul_cancel₀ _ hm.ne']
    have h2 : sin θ * v = d * Bcoef θ φ ψ (θ - φ) + Ccoef θ φ ψ (θ - φ) := by
      simp only [hv_def, hFIV_def, armIV]; field_simp
    rw [h2]; linarith
  have hcφ : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsχ : sin (θ - φ) ≤ cos φ := by
    rw [← sin_pi_div_two_sub]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos])
      (by linarith)
  have htan := mul_cos_le_sin hφ.le (by linarith [pi_pos] : φ < π / 2)
  have hsφ : 0 < sin φ := tri.hsφ
  have hcosχ : cos (θ - φ) = cos θ * cos φ + sin θ * sin φ := cos_sub θ φ
  have hu_of : ∀ w : ℝ, 0 ≤ w → w ≤ v → cos θ + (1 + w) * φ ≤ u := fun w hw hwv =>
    u_lower hs hs1 hc hd hcφ hsφ htan hsχ (by rw [hP, hcosχ]) hw hwv
  have hu1 := hu_of 0 le_rfl hv0
  have hv1 : 1 ≤ v := by
    have := cos_add_three_quarters_gt_one hθ₀ hθ
    linarith
  have hu2 := hu_of 1 zero_le_one hv1
  have hVlow : cos (2 * (θ / 2)) + θ / 2 ≤ V := by
    rw [show 2 * (θ / 2) = θ by ring]; linarith
  -- the gap lemma
  have hcL : 0 < 1 - cos (θ / 2) := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hL₀
    rw [cos_zero] at this; linarith
  set ξ := -(sin θ * Nres θ φ ψ) / (1 - cos (θ / 2)) with hξ_def
  have hξ : 0 ≤ ξ := div_nonneg (by nlinarith) hcL.le
  have hzint : IntervalIntegrable z volume 0 (θ / 2) := by simpa using i1
  have hzb : ∀ y ∈ Icc 0 (θ / 2), min 1 ((1 + u + y) / 2) ≤ z y := by
    intro y hy
    simp only [hz_def, hZ_def]
    split_ifs with h
    · exact le_trans (min_le_left _ _)
        (midArm_deriv_ge hθ₀ hθ hd (by linarith [hy.2]))
    · have := armIVd_ge hθ₀ hθ (ψ := ψ) hd hφj (x := θ - φ - y) (by linarith) (by linarith [hy.1])
      simp only [sub_sub_cancel] at this
      exact le_trans (min_le_right _ _) this
  have hI1c : I1 - Ic = (1 - V) * (1 - cos (θ / 2)) + sin θ * Nres θ φ ψ := by linarith
  have hW : (∫ y in (0 : ℝ)..θ / 2, (1 - cos y) / (1 - cos (θ / 2)) * z y) + ξ ≤ 1 - V := by
    have e : ∫ y in (0 : ℝ)..θ / 2, (1 - cos y) / (1 - cos (θ / 2)) * z y =
        (I1 - Ic) / (1 - cos (θ / 2)) := by
      rw [← intervalIntegral.integral_sub hzint iC, ← intervalIntegral.integral_div]
      congr 1; ext y; ring
    rw [e, hξ_def, hI1c]
    apply le_of_eq
    field_simp
    ring
  have hK : ∫ y in (0 : ℝ)..θ / 2, kernelK (θ / 2) y * z y ≤ u + ξ := by
    have e : ∫ y in (0 : ℝ)..θ / 2, kernelK (θ / 2) y * z y =
        Is - sin (θ / 2) / (1 - cos (θ / 2)) * (I1 - Ic) := by
      rw [← intervalIntegral.integral_sub hzint iC, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub iS ((hzint.sub iC).const_mul _)]
      congr 1; ext y; simp only [kernelK]; ring
    have hIs : Is = cos θ * Nres θ φ ψ + d - (V - 1) * sin (θ / 2) := by linarith
    have e2 : Is - sin (θ / 2) / (1 - cos (θ / 2)) * (I1 - Ic) =
        cos θ * Nres θ φ ψ + d + ξ * sin (θ / 2) := by
      rw [hIs, hI1c, hξ_def]
      field_simp
      ring
    rw [e, e2]
    have h1 : cos θ * Nres θ φ ψ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hN
    have h2 : d ≤ u := by
      rw [hu_def, le_div_iff₀ hs]; exact mul_le_of_le_one_right hd hs1
    have h3 : ξ * sin (θ / 2) ≤ ξ := mul_le_of_le_one_right hξ (sin_le_one _)
    linarith only [h1, h2, h3]
  have := endpoint_gap hL₀ hLπ hu0 hξ hzint hzb hK hW
  linarith only [this, hVlow]

/-- The hypothesis `hB` of `acuteParameters_of_appendixA'`. -/
theorem boundarySign_of_phiStar (hφ : ∃! x : ℝ, PhiStarSpec x) :
    ∀ θ : ℝ, φStar < θ → θ ≤ π / 2 → BoundarySign θ := by
  intro θ h₀ h₁
  have hpos : 0 < φStar := (Classical.epsilon_spec hφ.exists : PhiStarSpec φStar).1
  exact boundarySign (by linarith) h₁

end AngledSofa.FivePhase
