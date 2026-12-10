import SofaProof.ObtuseFive.GSimpleArm
import SofaProof.ObtuseFive.SharpTheta2

/-!
# The first test inequality of Lemma A.2.1 at the Gerver roots (Lemma 16.4.2)

The proof of Lemma 16.4.2 checks `s v P_κ > m 𝒱_T` ("For the first inequality, put
`ω = θ - 2φ` ..."). In the Lean normalization (`∂_κ = e^{kφ} ∂_d`) this reads
`b · slopeP > Mf · TdOf`, i.e. `-b + TdOf · Mf / slopeP < 0`. We use:
* `TdOf ≤ sin ω - s ≤ (1 - s) sin ω` (the subtracted integral in (A.2.x) is positive);
* `m < 3v/2`, from `d sin φ < b` (by the projection inequality);
* `slopeP ≥ sin χ - sin φ (1 + (ψ - φ)/(2s))` and an elementary trigonometric estimate with
  `s > 0.9367`, `cos(θ/2) > 0.57` for `θ < θ₂ < arccos(-7/20)`.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set intervalIntegral MeasureTheory AngledSofa.FivePhase

/-- `𝒱_T ≤ e^{kφ} (sin (θ - 2φ) - s)`: in Lean normalization `TdOf ≤ sin (θ - 2φ) - s`. -/
theorem TdOf_le {θ φ ψ : ℝ} (hs : 0 < sin θ) (hφ : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ : ψ ≤ π / 2) :
    TdOf θ φ ψ ≤ sin (θ - 2 * φ) - sin θ := by
  set k := cos θ / sin θ with hk
  set g : ℝ → ℝ := fun t =>
    exp (k * (t - φ)) * (sin (θ - φ - t) - sin (θ + φ - t) / 2) - sin θ / 2 with hg
  have key1 : ∀ t, cos θ * sin (θ - φ - t) - sin θ * cos (θ - φ - t) = -sin (φ + t) := by
    intro t
    rw [show θ - φ - t = θ - (φ + t) by ring, sin_sub, cos_sub]
    linear_combination (-sin (φ + t)) * sin_sq_add_cos_sq θ
  have key2 : ∀ t, cos θ * sin (θ + φ - t) - sin θ * cos (θ + φ - t) = -sin (t - φ) := by
    intro t
    rw [show θ + φ - t = θ - (t - φ) by ring, sin_sub θ (t - φ), cos_sub θ (t - φ)]
    linear_combination (-sin (t - φ)) * sin_sq_add_cos_sq θ
  have hD : ∀ t, HasDerivAt g (exp (k * (t - φ)) * (-sin (φ + t) + sin (t - φ) / 2) / sin θ) t := by
    intro t
    have h1 : HasDerivAt (fun t => exp (k * (t - φ))) (exp (k * (t - φ)) * k) t := by
      have := ((hasDerivAt_id t).sub_const φ).const_mul k
      simpa using this.exp
    have h2 : HasDerivAt (fun t => sin (θ - φ - t) - sin (θ + φ - t) / 2)
        (-cos (θ - φ - t) + cos (θ + φ - t) / 2) t := by
      have a := ((hasDerivAt_id t).const_sub (θ - φ)).sin
      have b := ((hasDerivAt_id t).const_sub (θ + φ)).sin
      refine (a.sub (b.div_const 2)).congr_deriv ?_
      simp only [id]; ring
    refine ((h1.mul h2).sub_const (sin θ / 2)).congr_deriv ?_
    have e1 := key1 t
    have e2 := key2 t
    set e := exp (k * (t - φ))
    have : e * k * (sin (θ - φ - t) - sin (θ + φ - t) / 2) +
        e * (-cos (θ - φ - t) + cos (θ + φ - t) / 2) =
        e * ((cos θ * sin (θ - φ - t) - sin θ * cos (θ - φ - t)) -
          (cos θ * sin (θ + φ - t) - sin θ * cos (θ + φ - t)) / 2) / sin θ := by
      rw [hk]; field_simp; ring
    rw [this, e1, e2]; ring
  have hanti : AntitoneOn g (Icc φ ψ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    have hst : 0 ≤ sin (t - φ) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩
    have hsφ : 0 ≤ sin φ :=
      sin_nonneg_of_nonneg_of_le_pi hφ (by linarith [pi_pos])
    have hdiff : sin (φ + t) - sin (t - φ) = 2 * cos t * sin φ := by
      rw [sin_add, sin_sub]; ring
    have : -sin (φ + t) + sin (t - φ) / 2 ≤ 0 := by nlinarith [mul_nonneg hct hsφ]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le this) hs.le
  have h := hanti ⟨le_rfl, hφψ⟩ ⟨hφψ, le_rfl⟩ hφψ
  simp only [hg, sub_self, mul_zero, exp_zero, one_mul] at h
  have e1 : θ - φ - φ = θ - 2 * φ := by ring
  have e2 : θ + φ - φ = θ := by ring
  rw [e1, e2] at h
  have : TdOf θ φ ψ = exp (k * (ψ - φ)) * (sin (θ - φ - ψ) - sin (θ + φ - ψ) / 2) - sin θ / 2 :=
    rfl
  rw [this]
  linarith

/-- `slopeP ≥ sin χ - sin φ (1 + (ψ - φ)/(2s))` (the first integral of (A.2.x) minus the
correction, with `k ≤ 0`). -/
theorem slopeP_ge {θ φ ψ : ℝ} (hs : 0 < sin θ) (hc : cos θ ≤ 0) (hφ : 0 ≤ sin φ)
    (hφψ : φ ≤ ψ) (hψ : φ + ψ ≤ θ) :
    sin (θ - φ) - sin φ * (1 + (ψ - φ) / (2 * sin θ)) ≤ slopeP θ φ ψ := by
  obtain ⟨-, h2⟩ := Bcoef_bounds (x := θ - φ) hs hc hψ (by linarith) le_rfl
  unfold slopeP
  nlinarith

/-- `s > 0.9367` and `cos (θ/2) > 0.57` on `[π/2, θ₂)`, from `θ₂ < arccos (-7/20)`. -/
theorem trig_θ₂ {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    0.9367 < sin θ ∧ 0.57 < cos (θ / 2) ∧ -(7 / 20) < cos θ ∧ cos θ ≤ 0 := by
  have hc := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hs86, -, -, hc0, -, -, -⟩ := obtuse_trig hθ.1 hθ₁
  have hsc := sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, by linarith, hc0⟩
  · nlinarith
  · have h2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
      have := cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      exact this
    have hpos : 0 < cos (θ / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos]⟩
    nlinarith

/-- **The trigonometric estimate behind `s v P_κ > m 𝒱_T`** (proof of Lemma 16.4.2): with
`ω = θ - 2φ`, `(3/(2s)) (1 - s) sin ω < sin χ - sin φ (1 + (ψ - φ)/(2s))`. -/
theorem trig_testA {θ φ ψ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) (hφ : 0 < φ) (hφψ : φ < ψ)
    (hψ : ψ < θ / 2) :
    3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ)) <
      sin (θ - φ) - sin φ * (1 + (ψ - φ) / (2 * sin θ)) := by
  obtain ⟨hs, hch, -, -⟩ := trig_θ₂ hθ
  have hs0 : 0 < sin θ := by linarith
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  set ε := θ / 2 - φ with hε
  have hε0 : 0 < ε := by linarith
  have hεπ : ε ≤ π / 2 := by linarith [pi_pos]
  have hsε : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hdiff : sin (θ - φ) - sin φ = 2 * cos (θ / 2) * sin ε := by
    have e1 : θ - φ = θ / 2 + ε := by rw [hε]; ring
    have e2 : φ = θ / 2 - ε := by rw [hε]; ring
    have h1 : sin (θ - φ) = sin (θ / 2) * cos ε + cos (θ / 2) * sin ε := by
      rw [e1, sin_add]
    have h2 : sin φ = sin (θ / 2) * cos ε - cos (θ / 2) * sin ε := by
      rw [← sin_sub, ← e2]
    rw [h1, h2]; ring
  have hω : sin (θ - 2 * φ) ≤ 2 * sin ε := by
    have : θ - 2 * φ = 2 * ε := by rw [hε]; ring
    rw [this, sin_two_mul]
    have := cos_le_one ε
    nlinarith
  have hω0 : 0 ≤ sin (θ - 2 * φ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hjordan := mul_le_sin hε0.le hεπ
  have hεle : ε ≤ π / 2 * sin ε := by
    have hpi := pi_pos
    have : 2 / π * ε * (π / 2) = ε := by field_simp
    nlinarith
  have hsφ0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.le (by linarith [pi_pos])
  have hsφ1 := sin_le_one φ
  have hℓ : sin φ * (ψ - φ) < ε := by
    have : sin φ * (ψ - φ) ≤ ψ - φ := by nlinarith
    linarith
  -- multiply through by `2 s`
  have key : 3 * ((1 - sin θ) * sin (θ - 2 * φ)) <
      2 * sin θ * (sin (θ - φ) - sin φ) - sin φ * (ψ - φ) := by
    rw [hdiff]
    have h1 : 3 * ((1 - sin θ) * sin (θ - 2 * φ)) ≤ 6 * (1 - sin θ) * sin ε := by
      have : 0 ≤ 1 - sin θ := by linarith [sin_le_one θ]
      nlinarith
    have h2 : 4 * 0.57 * sin θ * sin ε ≤ 2 * sin θ * (2 * cos (θ / 2) * sin ε) := by
      have := mul_pos hs0 hsε
      nlinarith
    have hpi := pi_lt_d2
    have h3 : 6 * (1 - sin θ) * sin ε + π / 2 * sin ε < 4 * 0.57 * sin θ * sin ε := by
      have : 6 * (1 - sin θ) + π / 2 < 4 * 0.57 * sin θ := by linarith
      nlinarith
    linarith
  have e : sin (θ - φ) - sin φ * (1 + (ψ - φ) / (2 * sin θ)) =
      (2 * sin θ * (sin (θ - φ) - sin φ) - sin φ * (ψ - φ)) / (2 * sin θ) := by
    field_simp; ring
  rw [e, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-- `u sin φ < v`: `d sin φ < b`, from the projection inequality and
`sin χ sin σ = s sin ψ + sin φ sin L`. -/
theorem gerver_d_sin_lt {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) : dOf θ φ ψ * sin φ < bOf θ φ ψ := by
  have hP := gerver_projection hθ hroot
  obtain ⟨-, -, -, hd0, hb0⟩ := gerver_root_facts hθ hroot
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hs : 0 < sin θ := by linarith [(trig_θ₂ hθ).1]
  have hid := sin_mul_sin_identity θ φ ψ
  have hsψ : 0 < sin ψ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsσ : 0 < sin (φ + ψ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsL : 0 < sin (θ - (φ + ψ)) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hχ1 := sin_le_one (θ - φ)
  have e : θ - φ - ψ = θ - (φ + ψ) := by ring
  rw [e] at hid
  have h1 : sin φ * sin (θ - (φ + ψ)) < sin (φ + ψ) := by
    have := mul_pos hs hsψ
    nlinarith
  by_contra hcon
  push Not at hcon
  have h2 : bOf θ φ ψ * sin (θ - (φ + ψ)) ≤ dOf θ φ ψ * sin φ * sin (θ - (φ + ψ)) :=
    mul_le_mul_of_nonneg_right hcon hsL.le
  have h3 : dOf θ φ ψ * (sin φ * sin (θ - (φ + ψ))) < dOf θ φ ψ * sin (φ + ψ) :=
    mul_lt_mul_of_pos_left h1 hd0
  nlinarith

/-- **The first test inequality of Lemma A.2.1 at every Gerver root over `[π/2, θ₂)`**:
`s v P_κ > m 𝒱_T`, in Lean normalization `-b + T_d M / p < 0` (proof of Lemma 16.4.2). -/
theorem gerver_testA {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hroot : GerverTypeRoot θ φ ψ lam) :
    -bOf θ φ ψ + TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < 0 := by
  have hdsin := gerver_d_sin_lt hθ hroot
  obtain ⟨-, -, -, hd0, hb0⟩ := gerver_root_facts hθ hroot
  obtain ⟨hs9, -, -, hc0⟩ := trig_θ₂ hθ
  have hθ₁ := hθ.2.trans θ₂_lt_two_pi_div_three
  obtain ⟨hφ, hφψ, hψ, -⟩ := hroot
  have hs : 0 < sin θ := by linarith
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  have hsχ : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsχ1 := sin_le_one (θ - φ)
  have hslope := slopeP_ge hs hc0 hsφ.le hφψ.le (by linarith)
  have htrig := trig_testA hθ hφ hφψ hψ
  have hTd := TdOf_le hs hφ.le hφψ.le (by linarith [pi_pos])
  have hω1 := sin_le_one (θ - 2 * φ)
  have hω0 : 0 ≤ sin (θ - 2 * φ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  have hTd' : TdOf θ φ ψ ≤ (1 - sin θ) * sin (θ - 2 * φ) := by nlinarith
  have hτ0 : 0 ≤ (1 - sin θ) * sin (θ - 2 * φ) :=
    mul_nonneg (by linarith [sin_le_one θ]) hω0
  have hM0 : 0 ≤ Mf θ φ ψ := by
    unfold Mf; positivity
  have hM : Mf θ φ ψ ≤ 3 * bOf θ φ ψ / (2 * sin θ) := by
    unfold Mf
    rw [div_le_div_iff₀ hs (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsχ1 hb0.le
    have h2 : dOf θ φ ψ * sin φ + 2 * (bOf θ φ ψ * sin (θ - φ)) ≤ 3 * bOf θ φ ψ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hs.le
    nlinarith
  have hp : 3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ)) < slopeP θ φ ψ := by linarith
  have hp0 : 0 < slopeP θ φ ψ := by
    have : 0 ≤ 3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ)) := by positivity
    linarith
  have h1 : TdOf θ φ ψ * Mf θ φ ψ ≤ (1 - sin θ) * sin (θ - 2 * φ) * Mf θ φ ψ :=
    mul_le_mul_of_nonneg_right hTd' hM0
  have h2 : (1 - sin θ) * sin (θ - 2 * φ) * Mf θ φ ψ ≤
      (1 - sin θ) * sin (θ - 2 * φ) * (3 * bOf θ φ ψ / (2 * sin θ)) :=
    mul_le_mul_of_nonneg_left hM hτ0
  have h3 : (1 - sin θ) * sin (θ - 2 * φ) * (3 * bOf θ φ ψ / (2 * sin θ)) =
      bOf θ φ ψ * (3 / (2 * sin θ) * ((1 - sin θ) * sin (θ - 2 * φ))) := by ring
  have h4 := mul_lt_mul_of_pos_left hp hb0
  have : TdOf θ φ ψ * Mf θ φ ψ / slopeP θ φ ψ < bOf θ φ ψ := by
    rw [div_lt_iff₀ hp0]; linarith
  linarith

end AngledSofa.ObtuseFive
