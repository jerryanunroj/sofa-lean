import SofaProof.ThreePhase.Theta2

/-!
# A sharp upper bound on `θ₂`: `cos θ₂ > -7/20`

Section 16.1 works on `[π/2, θ₂]` with the bounds (16.1.1)
`𝖺 = |cos θ| < 1/√8`, `s² > 7/8`, `𝗸 < 1/√7`, which rest on the upper bound `θ₂ < 110.7°`
(that is, `θ₂ < Θ(1/√8)`).  We prove the slightly stronger `θ₂ < arccos (-7/20) ≈ 110.49°`, so
`𝖺 < 7/20 < 1/√8` on `[π/2, θ₂]` (`neg_cos_lt_of_le_θ₂`).

The proof is a sign check at `θ* = arccos (-7/20)`, as for the left endpoint
`arccos (-1/3)` in `ThreePhase/Theta2.lean`: there `Γ₂(θ*) > 0`, because
`h₂(θ*) < π/4 < T(θ*)`.  Here `h₂ = θ/2 - t₂` and `T = arctan (k x) / k`, with
`k = √(-κ₃²) = √(17/117)` and `k x = √51 / 23`.  Since a nonnegative value of `Γ₂` forces
positive values to its right on `I₃` (`Γ₂_pos_of_nonneg_range`), the zero `θ₂` lies to the
left of `θ*`.
-/

noncomputable section

namespace AngledSofa

open Real Set

namespace ThreePhaseMatch

/-- The trial angle `θ* = arccos (-7/20) ≈ 110.487°`. -/
def θStar : ℝ := arccos (-(7 / 20))

lemma cos_θStar : cos θStar = -(7 / 20) := cos_arccos (by norm_num) (by norm_num)

lemma sin_θStar_sq : sin θStar ^ 2 = 351 / 400 := by
  rw [θStar, sin_arccos, sq_sqrt (by norm_num)]; norm_num

lemma θStar_bounds : π / 2 < θStar ∧ θStar < π := by
  constructor
  · by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h)
    linarith
  · exact arccos_lt_pi.2 (by norm_num)

lemma θStar_mem : θStar ∈ threePhaseRange := by
  constructor
  · exact strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  · exact strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)

/-- `h₂(θ*) < π/4`: the trial switch `t₂` lies to the right of `θ*/2 - π/4`. -/
lemma hTwo_θStar_lt : hTwo θStar < π / 4 := by
  set θ := θStar with hθ
  obtain ⟨h1, h2⟩ := θStar_bounds
  rw [← hθ] at h1 h2
  have hs := sin_pos' h1 h2
  have hb : 0 < bb θ := by unfold bb; linarith [cos_neg' h1 h2]
  have hc : cos θ = -(7 / 20) := cos_θStar
  set p := cos (θ / 2) with hp
  set q := sin (θ / 2) with hq
  have hp0 : 0 < p := cos_half_pos h1 h2
  have hq0 : 0 < q := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hcθ : cos θ = 2 * p ^ 2 - 1 := by rw [hp, ← cos_two_mul]; ring_nf
  have hsθ : sin θ = 2 * q * p := by rw [hp, hq, ← sin_two_mul]; ring_nf
  have hpq : q ^ 2 + p ^ 2 = 1 := sin_sq_add_cos_sq _
  have hp2 : p ^ 2 = 13 / 40 := by linarith
  have hq2 : q ^ 2 = 27 / 40 := by linarith
  have hpb : p ≤ 0.570088 := by nlinarith
  have hpb' : 0.570087 ≤ p := by nlinarith
  have hqb : q ≤ 0.821584 := by nlinarith
  have hqb' : 0.821583 ≤ q := by nlinarith
  have h22 : 0.707106 ≤ sqrt 2 / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hF : 0 < F₂ θ (θ / 2 - π / 4) := by
    unfold F₂ bb
    simp only [cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
    rw [hc, hsθ, ← hp, ← hq]
    have hpq' : p * q ≤ 0.468375 := by nlinarith
    have hX : 0.71174 ≤ 17 / 20 * (p + q) - 4 * (p * q) * (q - p) := by
      have : (p * q) * (q - p) ≤ 0.468375 * 0.251497 :=
        mul_le_mul hpq' (by linarith) (by linarith) (by norm_num)
      nlinarith
    have expand : (1 / 2 - -(7 / 20)) * (p * (sqrt 2 / 2) + q * (sqrt 2 / 2)) -
        2 * (2 * q * p) * (q * (sqrt 2 / 2) - p * (sqrt 2 / 2)) - 1 / 2 =
        sqrt 2 / 2 * (17 / 20 * (p + q) - 4 * (p * q) * (q - p)) - 1 / 2 := by ring
    rw [expand]
    have : 0.707106 * 0.71174 ≤ sqrt 2 / 2 * (17 / 20 * (p + q) - 4 * (p * q) * (q - p)) :=
      mul_le_mul h22 hX (by norm_num) (by positivity)
    norm_num at this ⊢
    linarith
  have ht0 : 0 ≤ θ / 2 - π / 4 := by linarith
  have ht1 : θ / 2 - π / 4 ≤ π / 2 := by linarith [pi_gt_three]
  have : θ / 2 - π / 4 < tTwo θ := by
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn
      ⟨(tTwo_pos h1 h2).le, (tTwo_lt_pi_div_two h1 h2).le⟩ ⟨ht0, ht1⟩ hle
    rw [F₂_tTwo h1 h2] at this
    linarith
  unfold hTwo
  linarith

/-- `tan 0.29939 < 0.3104`. -/
lemma tan_upper : tan 0.29939 < 0.3104 := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 0.29939 := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 < y := by rw [hy]; norm_num
  have hsb := sin_bound (x := y) (by rw [abs_of_pos hy0, hy]; norm_num)
  have hs' := (abs_le.1 hsb).2
  have hc := cos_bound (x := y) (by rw [abs_of_pos hy0, hy]; norm_num)
  have hc' := (abs_le.1 hc).1
  rw [abs_of_pos hy0] at hs' hc'
  have hcpos : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by
    rw [hy]; linarith [pi_gt_three]⟩
  rw [tan_eq_sin_div_cos, div_lt_iff₀ hcpos]
  have h1 : sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 100 := by linarith
  have h2 : 1 - y ^ 2 / 2 - y ^ 4 * (5 / 96) ≤ cos y := by linarith
  have h3 : y - y ^ 3 / 6 + y ^ 5 / 100 < 0.3104 * (1 - y ^ 2 / 2 - y ^ 4 * (5 / 96)) := by
    rw [hy]; norm_num
  nlinarith

/-- `T(θ*) > π/4`: the middle arms started with speed `2` have not met by `π/4`. -/
lemma Tm_θStar_gt : π / 4 < Tm θStar := by
  set θ := θStar with hθ
  obtain ⟨h1, h2⟩ := θStar_bounds
  rw [← hθ] at h1 h2
  have hs := sin_pos' h1 h2
  have hc : cos θ = -(7 / 20) := cos_θStar
  have hs2 : sin θ ^ 2 = 351 / 400 := sin_θStar_sq
  have hK : kappa3Sq θ = -(17 / 117) := by
    unfold kappa3Sq; rw [hc, hs2]; norm_num
  have hd : dd θ = -(3 / 20) := by unfold dd; rw [hc]; norm_num
  rw [Tm_eq (by rw [hK]; norm_num), hK, hd, neg_neg]
  set k := sqrt (17 / 117) with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 17 / 117 := sq_sqrt (by norm_num)
  have hkb : k ≤ 0.381182 := by nlinarith
  set x := sin θ / (1 - -(3 / 20)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : (k * x) ^ 2 = 51 / 529 := by
    rw [hx, mul_pow, div_pow, hk2, hs2]; norm_num
  have hkx : 0.3104 < k * x := by nlinarith [mul_nonneg hk0.le hx0]
  have hpi := pi_lt_d6
  have hy : k * (π / 4) ≤ 0.29939 := by nlinarith [pi_pos]
  have hy0 : 0 < k * (π / 4) := by positivity
  have htan : tan (k * (π / 4)) < k * x := by
    have : tan (k * (π / 4)) ≤ tan 0.29939 := by
      rcases eq_or_lt_of_le hy with e | e
      · rw [e]
      · exact (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos])
          (by linarith [pi_gt_three]) e).le
    linarith [tan_upper]
  have := arctan_lt_arctan_iff.2 htan
  rw [arctan_tan (by linarith [pi_pos]) (by linarith [pi_gt_three])] at this
  rw [lt_div_iff₀ hk0]
  linarith

lemma Γ₂_θStar_pos : 0 < Γ₂ θStar := by
  obtain ⟨h1, h2⟩ := θStar_bounds
  have hc : -(1 / 2) < cos θStar := by rw [cos_θStar]; norm_num
  have := pos_of_lt_Tm h1 h2 hc (h := hTwo θStar) (hTwo_pos h1 h2).le
    (by linarith [hTwo_lt_half h1 h2]) (by linarith [hTwo_θStar_lt, Tm_θStar_gt])
  exact this

/-- **`θ₂ < arccos (-7/20) ≈ 110.49°`**, sharpening `θ₂ < 2π/3`; this gives the bound
`𝖺 < 1/√8` of (16.1.1). -/
theorem θ₂_lt_θStar : θ₂ < θStar := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with e | e
  · have := Γ₂_θ₂; rw [← e] at this; linarith [Γ₂_θStar_pos]
  · have := Γ₂_pos_of_nonneg_range θStar_mem θ₂_mem e Γ₂_θStar_pos.le
    linarith [Γ₂_θ₂]

/-- On `[π/2, θ₂]`, `𝖺 = -cos θ < 7/20`. -/
theorem neg_cos_lt_of_le_θ₂ {θ : ℝ} (h0 : π / 2 ≤ θ) (h1 : θ ≤ θ₂) : -cos θ < 7 / 20 := by
  have h2 := θ₂_lt_θStar
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) θStar_bounds.2.le
    (h1.trans_lt h2)
  rw [cos_θStar] at this
  linarith

end ThreePhaseMatch

end AngledSofa
