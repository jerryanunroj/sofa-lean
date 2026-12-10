import SofaProof.FivePhase.Edges
import SofaProof.ObtuseFive.Centered
import SofaProof.ThreePhase.Theta2

/-!
# Crude pointwise bounds for the bound on `λ` (Section 16.1)

Elementary bounds on `[π/2, 2π/3)` for the weights and forcings of the decomposition
`w = α̃ + u β̃` of Lemma 16.1.1.  They give a crude a priori bound on the phase-I constant at
every root, which is what the compactness argument of Section 16.4.3 needs.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory
open AngledSofa.FivePhase

/-- The trigonometric facts used on `[π/2, 2π/3)`. -/
theorem obtuse_trig {θ : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) :
    0.86 < sin θ ∧ sin θ ≤ 1 ∧ -(1 / 2) < cos θ ∧ cos θ ≤ 0 ∧
      0 ≤ -(cos θ / sin θ) ∧ -(cos θ / sin θ) < 0.59 ∧ 1 / sin θ < 1.17 := by
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hc0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ₀ (by linarith [pi_pos])
  have hc1 : -(1 / 2) < cos θ :=
    ThreePhaseMatch.cos_gt_of_lt_two_pi_div_three (by linarith [pi_pos]) hθ₁
  have hsc := sin_sq_add_cos_sq θ
  have hs2 : 3 / 4 < sin θ ^ 2 := by nlinarith
  have hs86 : 0.86 < sin θ := by nlinarith
  have hk : -(cos θ / sin θ) * sin θ = -cos θ := by field_simp
  have hk0 : 0 ≤ -(cos θ / sin θ) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hc0 hs.le)
  refine ⟨hs86, sin_le_one θ, hc1, hc0, hk0, by nlinarith, ?_⟩
  rw [div_lt_iff₀ hs]; nlinarith

theorem exp_le_eight {x : ℝ} (hx : x ≤ 2) : exp x ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have h3 : exp x ≤ exp 2 := exp_le_exp.mpr hx
  have h4 := exp_pos 1
  nlinarith

/-- `F₀(t) ≤ t - φ` when `k ≤ 0`. -/
theorem F0_le_of {θ φ t : ℝ} (hk : cos θ / sin θ ≤ 0) (ht : φ ≤ t) : F0 θ φ t ≤ t - φ := by
  have hanti : AntitoneOn (fun t => F0 θ φ t - (t - φ)) (Ici φ) := by
    have hder : ∀ x, HasDerivAt (fun t => F0 θ φ t - (t - φ))
        (cos θ / sin θ * F0 θ φ x + 1 - 1) x := fun x =>
      (hasDerivAt_F0 θ φ x).sub ((hasDerivAt_id' x).sub_const φ)
    refine antitoneOn_of_deriv_nonpos (convex_Ici φ)
      (continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt).continuousOn
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hder x).deriv]
    have := F0_nonneg (θ := θ) (le_of_lt (mem_Ioi.mp hx))
    have := mul_nonpos_of_nonpos_of_nonneg hk this
    linarith
  have := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [F0_self, sub_self] at this
  linarith

theorem exp_k_le_one {θ φ t : ℝ} (hk : cos θ / sin θ ≤ 0) (ht : φ ≤ t) :
    exp (cos θ / sin θ * (t - φ)) ≤ 1 := by
  rw [← exp_zero]; exact exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hk (by linarith))

/-- The weight `e^{-k (t - φ)}` is at most `8` on an interval of length `2.1`. -/
theorem weight_le {θ φ t : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (ht : φ ≤ t)
    (ht' : t - φ ≤ 2.1) : exp (-(cos θ / sin θ) * (t - φ)) ≤ 8 := by
  obtain ⟨-, -, -, -, hk0, hk1, -⟩ := obtuse_trig hθ₀ hθ₁
  apply exp_le_eight
  have : -(cos θ / sin θ) * (t - φ) ≤ 0.59 * 2.1 :=
    mul_le_mul hk1.le ht' (by linarith) (by norm_num)
  linarith

/-- The phase-II forcing of the decomposition is bounded by `3`. -/
theorem abs_A₀_le {θ φ t : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (ht : φ ≤ t)
    (ht' : t - φ ≤ 2.1) :
    |-(1 / sin θ) * exp (cos θ / sin θ * (t - φ)) * ((1 + F0 θ φ t / sin θ) / 2 + cos θ)| ≤ 3 := by
  obtain ⟨hs, -, hc1, hc0, hk0, -, hq⟩ := obtuse_trig hθ₀ hθ₁
  have hk : cos θ / sin θ ≤ 0 := by linarith
  have hF := F0_le_of hk ht
  have hF0 := F0_nonneg (θ := θ) ht
  have hE := exp_k_le_one hk ht
  have hEp := exp_pos (cos θ / sin θ * (t - φ))
  have hqp : 0 < 1 / sin θ := by positivity
  have hFq : F0 θ φ t / sin θ = F0 θ φ t * (1 / sin θ) := by ring
  have hFq' : F0 θ φ t * (1 / sin θ) ≤ 2.1 * 1.17 :=
    mul_le_mul (hF.trans ht') hq.le hqp.le (by norm_num)
  have hFq0 : 0 ≤ F0 θ φ t * (1 / sin θ) := mul_nonneg hF0 hqp.le
  have hin0 : 0 < (1 + F0 θ φ t / sin θ) / 2 + cos θ := by rw [hFq]; linarith
  have hin1 : (1 + F0 θ φ t / sin θ) / 2 + cos θ ≤ 1.8 := by rw [hFq]; linarith
  rw [abs_le]
  have h1 : 1 / sin θ * exp (cos θ / sin θ * (t - φ)) ≤ 1.17 := by
    calc 1 / sin θ * exp (cos θ / sin θ * (t - φ)) ≤ 1.17 * 1 :=
          mul_le_mul hq.le hE hEp.le (by norm_num)
      _ = 1.17 := by norm_num
  have h2 : 0 ≤ 1 / sin θ * exp (cos θ / sin θ * (t - φ)) := by positivity
  constructor <;> nlinarith

/-- The phase-III forcing is bounded by `3`. -/
theorem abs_AM_le {θ φ t : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (ht : φ ≤ t) :
    |-(1 / sin θ) * exp (cos θ / sin θ * (t - φ)) * (1 + cos θ)| ≤ 3 := by
  obtain ⟨hs, -, hc1, hc0, hk0, -, hq⟩ := obtuse_trig hθ₀ hθ₁
  have hk : cos θ / sin θ ≤ 0 := by linarith
  have hE := exp_k_le_one hk ht
  have hEp := exp_pos (cos θ / sin θ * (t - φ))
  have h1 : 1 / sin θ * exp (cos θ / sin θ * (t - φ)) ≤ 1.17 := by
    calc 1 / sin θ * exp (cos θ / sin θ * (t - φ)) ≤ 1.17 * 1 :=
          mul_le_mul hq.le hE hEp.le (by norm_num)
      _ = 1.17 := by norm_num
  have h2 : 0 ≤ 1 / sin θ * exp (cos θ / sin θ * (t - φ)) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- The response forcing `B₀` is bounded by `0.59`. -/
theorem abs_B₀_le {θ φ t : ℝ} (hθ₀ : π / 2 ≤ θ) (hθ₁ : θ < 2 * π / 3) (ht : φ ≤ t) :
    |-(1 / (2 * sin θ)) * (exp (cos θ / sin θ * (t - φ)) * exp (cos θ / sin θ * (t - φ)))| ≤
      0.59 := by
  obtain ⟨hs, -, hc1, hc0, hk0, -, hq⟩ := obtuse_trig hθ₀ hθ₁
  have hk : cos θ / sin θ ≤ 0 := by linarith
  have hE := exp_k_le_one hk ht
  have hEp := exp_pos (cos θ / sin θ * (t - φ))
  have hEE : exp (cos θ / sin θ * (t - φ)) * exp (cos θ / sin θ * (t - φ)) ≤ 1 :=
    mul_le_one₀ hE hEp.le hE
  have hEE0 := mul_pos hEp hEp
  have h2 : 1 / (2 * sin θ) = 1 / 2 * (1 / sin θ) := by ring
  have h3 : 0 < 1 / (2 * sin θ) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- A strictly decreasing function with vanishing weighted sine moment changes sign, so it is
bounded by its total drop. -/
theorem abs_le_drop {e m : ℝ → ℝ} {φ b : ℝ} (hφb : φ < b) (hbπ : b - φ < π)
    (he : ∀ t, 0 < e t) (hec : Continuous e) (hm : Continuous m)
    (hanti : StrictAntiOn m (Icc φ b))
    (h0 : ∫ t in φ..b, m t * (e t * sin (t - φ)) = 0) :
    0 < m φ ∧ m b < 0 ∧ ∀ t ∈ Icc φ b, |m t| ≤ m φ - m b := by
  obtain ⟨x₀, hx₀, hpos, hneg⟩ := centered_sign hφb hbπ he hec hm hanti h0
  have h1 : 0 < m φ := hpos φ ⟨le_rfl, hx₀.1⟩
  have h2 : m b < 0 := hneg b ⟨hx₀.2, le_rfl⟩
  refine ⟨h1, h2, fun t ht => ?_⟩
  have h3 : m t ≤ m φ := hanti.antitoneOn ⟨le_rfl, hφb.le⟩ ht ht.1
  have h4 : m b ≤ m t := hanti.antitoneOn ht ⟨hφb.le, le_rfl⟩ ht.2
  rw [abs_le]; constructor <;> linarith

/-- The crude bound on a weighted moment. -/
theorem abs_moment_le {e m g : ℝ → ℝ} {φ b D E : ℝ} (hφb : φ ≤ b)
    (hm : ∀ t ∈ Icc φ b, |m t| ≤ D) (heE : ∀ t ∈ Icc φ b, |e t| ≤ E) (hg : ∀ t, |g t| ≤ 1) :
    |∫ t in φ..b, m t * (e t * g t)| ≤ D * E * (b - φ) := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hm φ ⟨le_rfl, hφb⟩)
  have hE : 0 ≤ E := (abs_nonneg _).trans (heE φ ⟨le_rfl, hφb⟩)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := φ) (b := b)
    (f := fun t => m t * (e t * g t)) (C := D * E) (fun x hx => by
      rw [uIoc_of_le hφb] at hx
      have hx' : x ∈ Icc φ b := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |m x| * (|e x| * |g x|) ≤ D * (E * 1) :=
            mul_le_mul (hm x hx') (mul_le_mul (heE x hx') (hg x) (abs_nonneg _) hE)
              (by positivity) hD
        _ = D * E := by ring)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ b - φ)] at this
  exact this

/-- The crude bound on a primitive. -/
theorem abs_primitive_le {A : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hA : ∀ t ∈ Icc a b, |A t| ≤ C) : |∫ t in a..b, A t| ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := A) (C := C)
    (fun x hx => by
      rw [uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs]; exact hA x ⟨hx.1.le, hx.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)] at this
  exact this

end AngledSofa.ObtuseFive
