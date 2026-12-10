import SofaProof.Obtuse.PatternI.S1959StepChord
import SofaProof.Obtuse.PatternI.S1959O
import SofaProof.Obtuse.PatternI.S1957Two

/-!
# The height estimate in the upper-overlap step of Proposition 19.5.9

We prove `Height1959 θ φ` for `π/2 < θ ≤ θc`: in the case `a = θ − b = φ > δ` of the
upper-overlap step of the proof of **Proposition 19.5.9**, the corner satisfies
`q₂(φ) > 1 − cos φ`.

Following the paper, with `a = φ`, `l = θ − 2a` and `λ = |c|/s`:

* both arms are nonnegative on `[a, θ − a]`, so **Lemma 19.5.6** (the first step of its proof,
  `S1957.arms_step` with multiplier `0`) gives `G(a) ≥ Z(l)`, hence
  `sG(a) ≥ sZ(l) = s(1 − e^{−λl})/(2|c|) ≥ l/(2(1 + λl))`, which exceeds `5/16` since `l > 1`
  and `λl < 3/5`;
* on `[0, a]` we have `G ≥ 0`, so (19.15) gives `ρ_β ≤ max(1, F)`, and its second bound gives
  `F ≤ 2` there; hence `∫_0^a ρ_β sin ≤ 2(1 − cos a) ≤ a²`;
* `q₂(a) = 1 − cos a − ∫_0^a ρ_β sin + sG(a) sin a` (Lemma 20.8.1), and `a² < sG(a) sin a`
  because `a < 1/4` (Lemma 19.5.5).

The paper bounds `ρ_β ≤ 1/(1 − sin a)` and `sG(a) > a`; the cruder constants used here suffice.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace S1959Step

variable {θ φ : ℝ} {K : Set ℝ²}

/-- `sZ(l) ≥ l/(2(1 + λl))` with `λ = u/s`. -/
lemma s_zarm_ge {s u l : ℝ} (hs : 0 < s) (hu : 0 < u) (hl : 0 ≤ l) :
    l / (2 * (1 + u / s * l)) ≤ s * P2086.Zarm s u l := by
  unfold P2086.Zarm
  set y := u / s * l with hy
  have hy0 : 0 ≤ y := by positivity
  have he : exp (-(u / s) * l) ≤ 1 / (1 + y) := by
    rw [show -(u / s) * l = -y by rw [hy]; ring, exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp y])
  have hsy : s * y = u * l := by rw [hy]; field_simp
  have h1 : y / (1 + y) ≤ 1 - exp (-(u / s) * l) := by
    have : 1 - 1 / (1 + y) = y / (1 + y) := by field_simp; ring
    linarith
  calc l / (2 * (1 + y)) = s * (y / (1 + y)) / (2 * u) := by
        rw [hy]; field_simp
    _ ≤ s * (1 - exp (-(u / s) * l)) / (2 * u) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h1 hs.le
    _ = s * ((1 - exp (-(u / s) * l)) / (2 * u)) := by ring

/-- **The height estimate in the upper-overlap step of Proposition 19.5.9**, at every cut `φ`
with the facts of Lemma 19.5.5. -/
theorem height1959_of (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) : Height1959 θ φ := by
  intro hφ K hK φF χG hZ hφF hχG hδφ
  have hθπ : θ < π := theta_lt_pi_of_le hθc
  have hs23 : 2 / 3 < sin θ := two_thirds_lt_sin two_thirds_lt_sin_θc hθ1 hθc
  have hs0 : 0 < sin θ := by linarith
  obtain ⟨hφ0, hφm, -, -, hφ4⟩ := hφ
  have hφ4 := hφ4 hδφ
  have hsn := C2076.sin_ne_zero_of_obtuse hθ1 hθπ
  have hcn := C2076.one_add_cos_ne_zero_of_obtuse hθ1 hθπ
  have h53 := cor1953 hθ1 hθc
  have hπ3 := pi_gt_three
  have hπ315 := pi_lt_d2
  -- the arms are nonnegative on the core `[φ, θ − φ]`
  have hnn : ∀ x ∈ Icc φ (θ - φ), 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x := fun x hx =>
    ⟨hZ.armF_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.1]),
      hZ.armG_nonneg ⟨by linarith [hx.1], by linarith [hx.2]⟩ (by linarith [hx.2])⟩
  -- Lemma 19.5.6: `G(φ) ≥ Z(l)`
  set l := θ - φ - φ with hl
  have hA := S1957.armHyp_of hθ1 hθπ hK (r := φ) (t := θ - φ) hφ0.le (by linarith)
    (by linarith) hnn zero_le_one le_rfl
  have hstep := S1957.arms_step hA (m := 0) le_rfl (by simp) (fun v hv => by
      have hv' : φ + v ∈ Icc φ (θ - φ) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simp only [zero_mul]
      exact ⟨(hnn _ hv').1, (hnn _ hv').2⟩) 0 ⟨le_rfl, by linarith⟩
  have hG : P2086.Zarm (sin θ) (-cos θ) l ≤ armG θ K φ := by
    have h := hstep.1
    simp only [S1957.lowG, S1957.Wsig, add_zero, sub_self, sub_zero, zero_mul, zero_div,
      one_mul, mul_one] at h
    exact h
  -- `sG(φ) > 5/16`
  have hu0 : 0 < -cos θ := by linarith [cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith)]
  have hu : -cos θ < 1 / 4 := by
    have e : -cos θ = sin (θ - π / 2) := by
      rw [show θ = (θ - π / 2) + π / 2 by ring, cos_add_pi_div_two]; ring_nf
    rw [e]
    linarith [sin_le (show 0 ≤ θ - π / 2 by linarith)]
  have hl1 : 1 < l := by linarith
  have hl2 : l < π / 2 := by linarith
  have hy : -cos θ / sin θ * l < 3 / 5 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs0]
    nlinarith
  have hsG : 5 / 16 < sin θ * armG θ K φ := by
    have h1 := s_zarm_ge hs0 hu0 (by linarith : (0 : ℝ) ≤ l)
    have h2 : 5 / 16 < l / (2 * (1 + -cos θ / sin θ * l)) := by
      have hy0 : 0 ≤ -cos θ / sin θ * l := by positivity
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left hG hs0.le
    linarith
  -- (19.15): `ρ_β ≤ 2` on `[0, φ]`
  have hρ : ∀ᵐ x, x ∈ Icc 0 φ → rhoBe K x ≤ 2 := by
    filter_upwards [ae_rhoBe_le hθ1 hθπ hK] with x hx hxI
    have hxI' : x ∈ Icc 0 θ := ⟨hxI.1, by linarith [hxI.2]⟩
    have hGx := hZ.armG_nonneg hxI' (by linarith [hxI.2])
    have hb := armF_bound hθ1 hθπ hK h53 hxI'
    have hF : armF θ K x ≤ 2 := by
      by_contra hF
      push Not at hF
      have hsF : 4 / 3 < sin θ * armF θ K x := by nlinarith
      rcases lt_or_ge (π / 2) (θ - x) with hy | hy
      · have hlt := one_add_cos_lt_sin (x := θ - x) hy (by linarith [hxI.1])
        have hsx : 0 < sin (θ - x) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hxI.1])
        nlinarith
      · set z := π / 2 - (θ - x) with hz
        have hz0 : 0 ≤ z := by linarith
        have hzφ : z < 1 / 4 := by linarith [hxI.1, hxI.2]
        have hc : cos (θ - x) = sin z := by rw [hz, sin_pi_div_two_sub]
        have hsn' : sin (θ - x) = cos z := by rw [hz, cos_pi_div_two_sub]
        have h1 := sin_le hz0
        have h2 : 1 - z ^ 2 / 2 ≤ cos z := one_sub_sq_div_two_le_cos
        rw [hc, hsn'] at hb
        have hcz : 31 / 32 ≤ cos z := by nlinarith
        have := mul_le_mul_of_nonneg_left hcz (by linarith : (0 : ℝ) ≤ sin θ * armF θ K x)
        nlinarith
    exact (hx hxI' hGx).trans (max_le (by norm_num) hF)
  -- the height of `c_β(φ)` and the corner
  have hT := vtxP_be_height_ge hθ1 hθπ hK.regular ⟨hφ0.le, by linarith⟩ hρ
  have e := C2087L.cornerH_eq_vtxP hsn hcn K φ
  have hcos : 1 - φ ^ 2 / 2 ≤ cos φ := one_sub_sq_div_two_le_cos
  have hsin : φ - φ ^ 3 / 6 < sin φ := sin_gt_sub_cube hφ0
  have hp2 : φ ^ 2 ≤ φ / 4 := by
    have h := mul_le_mul_of_nonneg_left hφ4.le hφ0.le
    rw [sq]; linarith
  have hp3 : φ ^ 3 ≤ φ / 16 := by
    have : φ ^ 3 = φ * φ ^ 2 := by ring
    rw [this]
    calc φ * φ ^ 2 ≤ φ * (φ / 4) := mul_le_mul_of_nonneg_left hp2 hφ0.le
      _ = φ ^ 2 / 4 := by ring
      _ ≤ φ / 16 := by linarith
  have hsφ : 95 / 96 * φ < sin φ := by linarith
  have hsφ0 : 0 < sin φ := by linarith
  have hkey : 5 / 16 * sin φ < sin θ * armG θ K φ * sin φ := mul_lt_mul_of_pos_right hsG hsφ0
  linarith

end S1959Step

/-- **The height estimate in the upper-overlap step of Proposition 19.5.9**
(`q₂(φ) > 1 − cos φ` when `a = θ − b = φ > δ`), at the reference cut `φ_G`. -/
theorem height1959 : ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → Height1959 θ (phiG θ) :=
  fun _ h1 h2 => S1959Step.height1959_of h1 h2

end AngledSofa.Obtuse.PatternI
