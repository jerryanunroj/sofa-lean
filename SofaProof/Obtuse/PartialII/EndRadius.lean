import SofaProof.Obtuse.PartialII.Deriv

/-!
# Lemma 18.6.2: the end radius of a partial turn

`lem1862 : Lem1862`: `s ϱ_A(0) > tan(ε/2)` for `0 ≤ ε < γ`. With Lemma 18.6.1 this gives the first
half of Theorem 18.1.1(b) (`qstarIILt`).

The proof follows the paper: Lemma 18.6.2 rests on the sign `N₁ > χ N₂ tan(ε/2)` of
Lemma 17.7.2 ("Signs of the endpoint coefficients") and on the phase comparison of Lemma 14.2.2.

* `cot_sub_mono`: `cot k − λ cot(λk)` is nondecreasing on `(0, g]` when `λ ≥ 1` and `λ g ≤ π/2`,
  since `sin x / x` decreases (`mul_sin_le_mul_sin`). With `λ = ν/2` this gives
  `2s cot ϰ − Q_ϰ ≤ 2a − Q_γ ≤ a`, where `Q_ϰ = σ̂ cot X_ϰ` and `a = −c` (`Q_γ ≥ a` is
  `sigmaHat_cos_X_ge`).
* `endRadius_identity`: `(s ϱ_A(0) − tan(ε/2)) cos(ε/2) χN₂ σ̂ = D'` with
  `D' = σ̂ cos X_ϰ (cos ε + 2a) + sin X_ϰ (2s² − 3a cos ε − 4 s sin ε)`.
* `D' > 0` from `Q_ϰ ≥ 2s cot ϰ − a` and the identity
  `sin ϰ · [(cos ε + 2a)(2s cot ϰ − a) + 2s² − 3a cos ε − 4s sin ε]
    = 2s²(1 − q) sin ϰ + 2a [q(2 + q) s − a(1 + 2q) sin ϰ]`, `q = cos ϰ`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set

/-- `sin x / x` decreases on `(0, π/2]`: `x sin y ≤ y sin x` for `0 < x ≤ y ≤ π/2`. -/
theorem mul_sin_le_mul_sin {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π / 2) :
    x * sin y ≤ y * sin x := by
  have hd : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun z => sin z / z)
      ((cos z * z - sin z * 1) / z ^ 2) z := fun z hz =>
    (hasDerivAt_sin z).div (hasDerivAt_id z) hz
  have hanti : AntitoneOn (fun z => sin z / z) (Ioc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (π / 2)) (fun z hz =>
      (hd z hz.1.ne').continuousAt.continuousWithinAt) (fun z hz => ?_) (fun z hz => ?_)
    · rw [interior_Ioc] at hz
      exact (hd z hz.1.ne').differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hz
      rw [(hd z hz.1.ne').deriv]
      have := mul_cos_le_sin hz.1 hz.2.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have h := hanti ⟨hx, hxy.trans hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy
  simp only at h
  rw [div_le_div_iff₀ (hx.trans_le hxy) hx] at h
  linarith

/-- The phase comparison: `cot k − λ cot(λk)` is nondecreasing on `(0, g]` for `λ ≥ 1`,
`λ g ≤ π/2` (Lemma 14.2.2, "Phase comparison", through Lemma 14.2.1). -/
theorem cot_sub_mono {l g k : ℝ} (hl : 1 ≤ l) (hk : 0 < k) (hkg : k ≤ g) (hlg : l * g ≤ π / 2) :
    cos k / sin k - l * (cos (l * k) / sin (l * k)) ≤
      cos g / sin g - l * (cos (l * g) / sin (l * g)) := by
  have hpi := pi_pos
  have hg0 : 0 < g := hk.trans_le hkg
  have hgl : g ≤ l * g := by nlinarith
  have hsin : ∀ z ∈ Ioc 0 g, 0 < sin z ∧ 0 < sin (l * z) ∧ 0 < l * z ∧ l * z ≤ π / 2 := by
    intro z hz
    have h1 : 0 < l * z := mul_pos (by linarith) hz.1
    have h2 : l * z ≤ π / 2 := le_trans (mul_le_mul_of_nonneg_left hz.2 (by linarith)) hlg
    exact ⟨sin_pos_of_pos_of_lt_pi hz.1 (by linarith [hz.2]),
      sin_pos_of_pos_of_lt_pi h1 (by linarith), h1, h2⟩
  have hd : ∀ z ∈ Ioc 0 g, HasDerivAt
      (fun z => cos z / sin z - l * (cos (l * z) / sin (l * z)))
      ((-sin z * sin z - cos z * cos z) / sin z ^ 2 -
        l * ((-sin (l * z) * l * sin (l * z) - cos (l * z) * (cos (l * z) * l)) /
          sin (l * z) ^ 2)) z := by
    intro z hz
    obtain ⟨h1, h2, -, -⟩ := hsin z hz
    have hlz : HasDerivAt (fun z => l * z) l z := by
      simpa using (hasDerivAt_id z).const_mul l
    have e1 := (hasDerivAt_cos z).div (hasDerivAt_sin z) h1.ne'
    have e2 := hlz.cos.div hlz.sin h2.ne'
    exact (e1.sub (e2.const_mul l)).congr_deriv (by ring)
  have hmono : MonotoneOn (fun z => cos z / sin z - l * (cos (l * z) / sin (l * z))) (Ioc 0 g) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 g) (fun z hz =>
      (hd z hz).continuousAt.continuousWithinAt) (fun z hz => ?_) (fun z hz => ?_)
    · rw [interior_Ioc] at hz
      exact (hd z ⟨hz.1, hz.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hz
      have hz' : z ∈ Ioc 0 g := ⟨hz.1, hz.2.le⟩
      rw [(hd z hz').deriv]
      obtain ⟨h1, h2, h3, h4⟩ := hsin z hz'
      have hc := mul_sin_le_mul_sin hz.1 (by nlinarith : z ≤ l * z) h4
      have hc' : sin (l * z) ≤ l * sin z := by
        have : z * sin (l * z) ≤ z * (l * sin z) := by linarith
        exact le_of_mul_le_mul_left this hz.1
      have e1 : -sin z * sin z - cos z * cos z = -1 := by nlinarith [sin_sq_add_cos_sq z]
      have e2 : -sin (l * z) * l * sin (l * z) - cos (l * z) * (cos (l * z) * l) = -l := by
        nlinarith [sin_sq_add_cos_sq (l * z)]
      rw [e1, e2]
      have hsq : sin (l * z) ^ 2 ≤ (l * sin z) ^ 2 := pow_le_pow_left₀ h2.le hc' 2
      have : 1 / sin z ^ 2 ≤ l * l / sin (l * z) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have e3 : -1 / sin z ^ 2 - l * (-l / sin (l * z) ^ 2) =
          l * l / sin (l * z) ^ 2 - 1 / sin z ^ 2 := by ring
      rw [e3]
      linarith
  exact hmono ⟨hk, hkg⟩ ⟨hg0, le_rfl⟩ hkg

/-- The algebraic identity behind `endRadius_identity`. -/
theorem endRadius_alg (c s χ cX sX ct st N : ℝ)
    (hN : N = 2 * (cX + χ * sX) * (s * ct + c * st) + (cX - χ * sX) * st)
    (ht : st ^ 2 + ct ^ 2 = 1) (hsc : s ^ 2 + c ^ 2 = 1) :
    ct * (s * N + 3 * (-c * ct + s * st) * (cX - χ * sX)) - (2 + c) * st * N =
      cX * (2 + c) * ((ct ^ 2 - st ^ 2) - 2 * c) +
        sX * χ * (2 * s ^ 2 + 3 * c * (ct ^ 2 - st ^ 2) - 4 * s * (2 * st * ct)) := by
  linear_combination (-c * st + ct * s - 2 * st) * hN +
    (-2 * (c ^ 2 * cX + c ^ 2 * χ * sX + 2 * c * cX - χ * sX)) * ht +
    (2 * (cX * ct ^ 2 + χ * ct ^ 2 * sX - χ * sX)) * hsc

/-- `sin ϰ · E = 2s²(1 − q) sin ϰ + 2a [q(2 + q)s − a(1 + 2q) sin ϰ]` (proof of Lemma 17.7.2,
"Signs of the endpoint coefficients"), with `cos ε = aq + sp`, `sin ε = sq − ap`. -/
theorem E_identity (a s p q : ℝ) (hp : p ≠ 0) :
    p * ((a * q + s * p + 2 * a) * (2 * s * (q / p) - a) + 2 * s ^ 2 - 3 * a * (a * q + s * p) -
      4 * s * (s * q - a * p)) =
      2 * s ^ 2 * (1 - q) * p + 2 * a * (q * (2 + q) * s - a * (1 + 2 * q) * p) := by
  field_simp
  ring

theorem E_pos {a s p q : ℝ} (ha0 : 0 < a) (hp : 0 < p) (hq1 : q < 1) (hqa : a ≤ q) (hps : p ≤ s) :
    0 < 2 * s ^ 2 * (1 - q) * p + 2 * a * (q * (2 + q) * s - a * (1 + 2 * q) * p) := by
  have hs : 0 < s := hp.trans_le hps
  have hq0 : 0 ≤ q := ha0.le.trans hqa
  have t1 : 0 < 2 * s ^ 2 * (1 - q) * p := by
    have := sub_pos.2 hq1; positivity
  have u1 : q * (2 + q) * p ≤ q * (2 + q) * s := mul_le_mul_of_nonneg_left hps (by positivity)
  have u2 : a * (1 + 2 * q) ≤ q * (2 + q) := by nlinarith
  have t2 : 0 ≤ q * (2 + q) * s - a * (1 + 2 * q) * p := by
    nlinarith [mul_le_mul_of_nonneg_right u2 hp.le]
  nlinarith

/-- The sign of `D'` from the phase bound `Q ≥ 2s cot ϰ − a`. -/
theorem D_pos {a s p q σ cX sX ce se : ℝ} (ha0 : 0 < a) (hp : 0 < p) (hq1 : q < 1)
    (hqa : a ≤ q) (hps : p ≤ s) (hsX : 0 < sX) (hce : ce = a * q + s * p)
    (hse : se = s * q - a * p) (hce0 : 0 < ce) (hQ : 2 * s * (q / p) - a ≤ σ * (cX / sX)) :
    0 < σ * cX * (ce + 2 * a) + sX * (2 * s ^ 2 - 3 * a * ce - 4 * s * se) := by
  have hE := E_identity a s p q hp.ne'
  rw [← hce, ← hse] at hE
  have hE' : 0 < (ce + 2 * a) * (2 * s * (q / p) - a) + 2 * s ^ 2 - 3 * a * ce - 4 * s * se :=
    pos_of_mul_pos_right (hE ▸ E_pos ha0 hp hq1 hqa hps) hp.le
  have hmono : (ce + 2 * a) * (2 * s * (q / p) - a) ≤ (ce + 2 * a) * (σ * (cX / sX)) :=
    mul_le_mul_of_nonneg_left hQ (by linarith)
  have e : σ * cX * (ce + 2 * a) + sX * (2 * s ^ 2 - 3 * a * ce - 4 * s * se) =
      sX * ((ce + 2 * a) * (σ * (cX / sX)) + 2 * s ^ 2 - 3 * a * ce - 4 * s * se) := by
    field_simp
    ring
  rw [e]
  exact mul_pos hsX (by linarith)

variable {θ ε : ℝ}

/-- The phase bound `Q_ϰ ≥ 2s cot ϰ − a` (Lemma 14.2.2, "Phase comparison"), `ϰ = γ − ε`,
`a = −cos θ`. -/
theorem Qk_ge (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    2 * sin θ * (cos (π - θ - ε) / sin (π - θ - ε)) - -cos θ ≤
      Teardrop.sigmaHat θ * (cos (XkII θ ε) / sin (XkII θ ε)) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  have hs0 := h.sin_pos
  have hσ0 := h.sigmaHat_pos
  have hν := h.ν_pos
  have hνs : Teardrop.ν θ * sin θ = Teardrop.sigmaHat θ := by
    rw [Teardrop.ν]; field_simp
  have hXk : XkII θ ε = Teardrop.ν θ / 2 * (π - θ - ε) := by rw [XkII]; ring
  have hlγ : Teardrop.ν θ / 2 * (π - θ) = Teardrop.X θ := by rw [← h.ν_mul_half_gamma]; ring
  have hl1 : 1 ≤ Teardrop.ν θ / 2 := by
    have hσs : 2 * sin θ ≤ Teardrop.sigmaHat θ := by
      have := h.sigmaHat_sq
      nlinarith [sin_sq_add_cos_sq θ]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hphase := cot_sub_mono hl1 (by linarith : 0 < π - θ - ε) (by linarith : π - θ - ε ≤ π - θ)
    (by rw [hlγ]; exact h.X_le_pi_div_two)
  rw [hlγ, ← hXk, cos_pi_sub, sin_pi_sub] at hphase
  have hXg := h.sigmaHat_cos_X_ge
  have hsXg := h.sin_X_pos
  have hQγ : -cos θ / Teardrop.sigmaHat θ ≤ cos (Teardrop.X θ) / sin (Teardrop.X θ) := by
    rw [div_le_div_iff₀ hσ0 hsXg]; linarith
  have e2 := mul_le_mul_of_nonneg_left hQγ (by linarith : (0 : ℝ) ≤ Teardrop.ν θ / 2)
  have e1 : Teardrop.ν θ / 2 * (-cos θ / Teardrop.sigmaHat θ) = -cos θ / (2 * sin θ) := by
    rw [← hνs]; field_simp
  have e4 : -cos θ / sin θ - -cos θ / (2 * sin θ) = -cos θ / (2 * sin θ) := by field_simp; ring
  have e5 := mul_le_mul_of_nonneg_left (show cos (π - θ - ε) / sin (π - θ - ε) -
    Teardrop.ν θ / 2 * (cos (XkII θ ε) / sin (XkII θ ε)) ≤ -cos θ / (2 * sin θ) by linarith)
    (by linarith : (0 : ℝ) ≤ 2 * sin θ)
  have e6 : 2 * sin θ * (-cos θ / (2 * sin θ)) = -cos θ := by field_simp
  rw [e6, mul_sub, ← mul_assoc, show 2 * sin θ * (Teardrop.ν θ / 2) = Teardrop.sigmaHat θ by
    rw [← hνs]; ring] at e5
  linarith

/-- The identity `(s ϱ_A(0) − tan(ε/2)) · cos(ε/2) · χN₂ · σ̂ = D'`. -/
theorem endRadius_identity (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    (sin θ * rhoA0II θ ε - tan (ε / 2)) * (cos (ε / 2) * chiN2II θ ε * Teardrop.sigmaHat θ) =
      Teardrop.sigmaHat θ * cos (XkII θ ε) * (cos ε + 2 * -cos θ) +
        sin (XkII θ ε) * (2 * sin θ ^ 2 - 3 * -cos θ * cos ε - 4 * sin θ * sin ε) := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  have hs0 := h.sin_pos.ne'
  have h20 := (Teardrop.two_add_cos_pos θ).ne'
  have hσχ := Teardrop.sigmaHat_mul_χ θ
  have hct : cos (ε / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hN := (chiN2II_pos h0 h1 hε0 hε1).ne'
  have hNe : chiN2II θ ε = 2 * (cos (XkII θ ε) + Teardrop.χ θ * sin (XkII θ ε)) *
      (sin θ * cos (ε / 2) + cos θ * sin (ε / 2)) +
      (cos (XkII θ ε) - Teardrop.χ θ * sin (XkII θ ε)) * sin (ε / 2) := by
    rw [chiN2II, PhiPlusII, PhiMinusII, sin_gbarII]
  have hG := endRadius_alg (cos θ) (sin θ) (Teardrop.χ θ) (cos (XkII θ ε)) (sin (XkII θ ε))
    (cos (ε / 2)) (sin (ε / 2)) (chiN2II θ ε) hNe (sin_sq_add_cos_sq _) (sin_sq_add_cos_sq θ)
  have hc2 : cos ε = cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2 := by
    have := cos_two_mul (ε / 2)
    rw [show 2 * (ε / 2) = ε by ring] at this
    rw [this]
    linear_combination sin_sq_add_cos_sq (ε / 2)
  have hs2 : sin ε = 2 * sin (ε / 2) * cos (ε / 2) := by
    have := sin_two_mul (ε / 2)
    rwa [show 2 * (ε / 2) = ε by ring] at this
  have hL : (sin θ * rhoA0II θ ε - tan (ε / 2)) * ((2 + cos θ) * cos (ε / 2) * chiN2II θ ε) =
      cos (ε / 2) * (sin θ * chiN2II θ ε + 3 * (-cos θ * cos (ε / 2) + sin θ * sin (ε / 2)) *
        (cos (XkII θ ε) - Teardrop.χ θ * sin (XkII θ ε))) -
        (2 + cos θ) * sin (ε / 2) * chiN2II θ ε := by
    rw [rhoA0II, mII, PhiMinusII, cos_gbarII, tan_eq_sin_div_cos]
    field_simp
  have e1 := congrArg (· * Teardrop.sigmaHat θ) (hL.trans hG)
  rw [hc2, hs2]
  apply mul_left_cancel₀ h20
  linear_combination e1 + (sin (XkII θ ε) * (2 * sin θ ^ 2 + 3 * cos θ *
    (cos (ε / 2) ^ 2 - sin (ε / 2) ^ 2) - 4 * sin θ * (2 * sin (ε / 2) * cos (ε / 2)))) * hσχ

/-- **Lemma 18.6.2** (the end radius): `s ϱ_A(0) > tan(ε/2)` for `0 ≤ ε < γ`. -/
theorem endRadius_gt (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) :
    tan (ε / 2) < sin θ * rhoA0II θ ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  have hκ0 : 0 < π - θ - ε := by linarith
  have hκγ : π - θ - ε ≤ π - θ := by linarith
  have ha0 : 0 < -cos θ := by
    have : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
    linarith
  obtain ⟨hX0, hX1⟩ := XkII_mem h0 h1 hε0 hε1
  have hsX : 0 < sin (XkII θ ε) := sin_pos_of_pos_of_lt_pi hX0 (by linarith)
  have hp : 0 < sin (π - θ - ε) := sin_pos_of_pos_of_lt_pi hκ0 (by linarith)
  have hce : cos ε = -cos θ * cos (π - θ - ε) + sin θ * sin (π - θ - ε) := by
    rw [show ε = (π - θ) - (π - θ - ε) by ring, cos_sub, cos_pi_sub, sin_pi_sub]
    ring_nf
  have hse : sin ε = sin θ * cos (π - θ - ε) - -cos θ * sin (π - θ - ε) := by
    rw [show ε = (π - θ) - (π - θ - ε) by ring, sin_sub, cos_pi_sub, sin_pi_sub]
    ring_nf
  have hq1 : cos (π - θ - ε) < 1 := by
    have : sin (π - θ - ε) ^ 2 + cos (π - θ - ε) ^ 2 = 1 := sin_sq_add_cos_sq _
    rcases (cos_le_one (π - θ - ε)).lt_or_eq with h' | h'
    · exact h'
    · rw [h'] at this; nlinarith
  have hqa : -cos θ ≤ cos (π - θ - ε) := by
    rw [← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi hκ0.le (by linarith) hκγ
  have hps : sin (π - θ - ε) ≤ sin θ := by
    rw [← sin_pi_sub θ]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hκγ
  have hce0 : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hD := D_pos ha0 hp hq1 hqa hps hsX hce hse hce0 (Qk_ge h0 h1 hε0 hε1)
  rw [← endRadius_identity h0 h1 hε0 hε1] at hD
  have hct : 0 < cos (ε / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hpos : 0 < cos (ε / 2) * chiN2II θ ε * Teardrop.sigmaHat θ :=
    mul_pos (mul_pos hct (chiN2II_pos h0 h1 hε0 hε1)) h.sigmaHat_pos
  have := pos_of_mul_pos_left hD hpos.le
  linarith

/-- **Lemma 18.6.2**. -/
theorem lem1862 : Lem1862 := fun _ h0 h1 _ hε => endRadius_gt h0 h1 hε.1 hε.2

/-- **Theorem 18.1.1(b)**, first half: `Q*_II(θ, ε) < T(θ)` for `0 < ε < γ`. -/
theorem qstarIILt : QstarIILt := qstarIILt_of lem1861 lem1862

/-- **Theorem 18.1.1(c)** from Theorem 18.1.1(a) and Lemma 18.2.2(c). -/
theorem thm1811c_of' (h1811a : Thm1811a) (h1822 : Lem1822c) : Thm1811c :=
  thm1811c_of h1811a qstarIILt h1822

end AngledSofa.Obtuse
