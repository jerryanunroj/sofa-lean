import SofaProof.FiveSofa.L1621Bridge
import SofaProof.FiveSofa.L1621LemSetup
import SofaProof.Obtuse.PatternI.S1955Main
import SofaProof.FiveSofa.L1621LemMain

/-!
# The available length (16.23) (proof of Lemma 16.3.1)

Put `Γ = θ - Φ`. The phase relations (16.4), `A = sλ sin Φ + ½ cos Φ` and
`B = sλ cos Φ - ½ sin Φ` with `A = ½ + a + s p`, `B = s(1 + v) - a p`, hold identically in the
coordinates `(θ, φ, ψ, λ)` with `Φ = φ` (`phaseA1955`, `phaseB1955`). Differentiating them along
a `GainDir` direction gives `sλ Φ̇ = (1 + ṗ) sin Γ + p cos Γ - cos θ v sin Φ - s v̇ sin Φ`
(θ-units). With `sλ ≥ 2 sin Γ`, `ṗ < 0` (Lemma 16.2.1), the first projection
`p sin Γ = cos Γ + s v sin Φ + (1 - cos Φ)/2`, the initial response `SineMomentV` and
`λ ≥ 1 + v` from (16.10), this gives
`(ℓ̇∗ - ξ∗)/s² = 1 - 2Φ̇ + ṗ ≤ (v - 1)/λ ≤ y/(1 + y)`, `y = (v - 1)/2`.

Main results: `phase1623_of (h1 : Lem1621) (h2 : SineMomentV) : Phase1623` and
`phase1623 : Phase1623`.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive
  AngledSofa.FiveSofa.L1631

local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- **The algebra of (16.23)** in θ-units. Here `cθ = cos θ = -a`, `(sφ, cφ) = (sin Φ, cos Φ)`,
`E1`, `E2` are the phase relations (16.4) (`A = sλ sin Φ + ½ cos Φ`, `B = sλ cos Φ - ½ sin Φ`)
and `D1`, `D2` their derivatives along the direction. -/
theorem phase1623_alg {s cθ sφ cφ lam p u v dφ dlam dp dv : ℝ}
    (hs : 0.93 ≤ s) (hsc : s ^ 2 + cθ ^ 2 = 1) (hc0 : cθ ≤ 0) (hc1 : -cθ < 7 / 20)
    (hφs : 0 < sφ) (hφc : 0 < cφ) (hφ1 : sφ ^ 2 + cφ ^ 2 = 1) (hφ2 : cφ ≤ 1)
    (hhalf : 1 - cφ ≤ s * sφ)
    (hp : p = s * u) (hu : 0 < u) (hv1 : 1 ≤ v) (hvu : -cθ * u ≤ v - 1)
    (h2av : 2 * (-cθ) * v < 1 + u)
    (E1 : 1 / 2 + -cθ + s * p = s * lam * sφ + cφ / 2)
    (E2 : s * (1 + v) - -cθ * p = s * lam * cφ - sφ / 2)
    (D1 : s + cθ * p + s * dp = cθ * lam * sφ + s * dlam * sφ + s * lam * cφ * dφ - sφ * dφ / 2)
    (D2 : cθ * (1 + v) + s * dv - s * p + cθ * dp =
      cθ * lam * cφ + s * dlam * cφ - s * lam * sφ * dφ - cφ * dφ / 2)
    (hdp : dp ≤ 0) (hdv : (1 + cθ) / 4 < -(s * dv)) :
    1 - 2 * dφ + dp ≤ (v - 1) / 2 / (1 + (v - 1) / 2) := by
  have hs0 : 0 < s := by linarith
  set sΓ := s * cφ - cθ * sφ with hsΓ
  set cΓ := cθ * cφ + s * sφ with hcΓ
  have hsΓ0 : 0 < sΓ := by
    have : 0 ≤ -cθ * sφ := mul_nonneg (by linarith) hφs.le
    have : 0 < s * cφ := mul_pos hs0 hφc
    linarith
  -- the two projections and the response of the phase
  have P1 : p * sΓ = cΓ + s * v * sφ + (1 - cφ) / 2 := by
    linear_combination cφ * E1 - sφ * E2 + (1 / 2) * hφ1
  have P2 : s * lam = sΓ + p * cΓ + s * v * cφ + sφ / 2 := by
    linear_combination -(sφ * E1 + cφ * E2) - s * lam * hφ1
  have Dl : s * lam * dφ = sΓ + p * cΓ + dp * sΓ - cθ * v * sφ - s * dv * sφ := by
    linear_combination -(cφ * D1 - sφ * D2) - s * lam * dφ * hφ1
  -- `λ ≥ 1 + v`, from (16.10)
  have hsp : 0 < s * p := by rw [hp]; positivity
  have hA : 0 < 1 / 2 + -cθ + s * p := by linarith
  have hB2 : 0 ≤ s * (1 + v) - -cθ * p - 2 * s := by
    have : s * (1 + v) - -cθ * p - 2 * s = s * (v - 1 - -cθ * u) := by rw [hp]; ring
    rw [this]; exact mul_nonneg hs0.le (by linarith)
  have hB : 0 < s * (1 + v) - -cθ * p := by linarith
  have hsl : s * lam = (1 / 2 + -cθ + s * p) * sφ + (s * (1 + v) - -cθ * p) * cφ := by
    rw [E1, E2]; linear_combination (-(s * lam)) * hφ1
  have hsl0 : 0 < s * lam := by
    rw [hsl]; exact add_pos (mul_pos hA hφs) (mul_pos hB hφc)
  have hAB : (1 / 2 + -cθ + s * p) ^ 2 + (s * (1 + v) - -cθ * p) ^ 2 = (s * lam) ^ 2 + 1 / 4 := by
    rw [E1, E2]; linear_combination ((s * lam) ^ 2 + 1 / 4) * hφ1
  have hsq : (s * lam) ^ 2 - (s * (1 + v)) ^ 2 =
      -cθ * (1 - cθ) + s ^ 2 * u * (1 + u - 2 * -cθ * v) := by
    rw [hp] at hAB
    linear_combination -hAB + (s ^ 2 * u ^ 2) * hsc
  have hsq0 : 0 ≤ -cθ * (1 - cθ) + s ^ 2 * u * (1 + u - 2 * -cθ * v) := by
    have : 0 ≤ -cθ * (1 - cθ) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ s ^ 2 * u * (1 + u - 2 * -cθ * v) :=
      mul_nonneg (mul_nonneg (sq_nonneg s) hu.le) (by linarith)
    linarith
  have hlam : s * (1 + v) ≤ s * lam := by
    by_contra h
    push_neg at h
    have := mul_self_lt_mul_self hsl0.le h
    rw [← sq, ← sq] at this
    linarith only [this, hsq, hsq0]
  -- `sλ ≥ 2 sin Γ`
  have h2Γ : 2 * sΓ ≤ s * lam := by
    have e : s * lam - 2 * sΓ = (1 / 2 + -cθ + s * p + 2 * cθ) * sφ +
        (s * (1 + v) - -cθ * p - 2 * s) * cφ := by rw [hsl, hsΓ]; ring
    have h1 : 0 ≤ (1 / 2 + -cθ + s * p + 2 * cθ) * sφ := mul_nonneg (by linarith) hφs.le
    have h2 := mul_nonneg hB2 hφc.le
    linarith
  -- `-p cos Γ ≤ a (v + 1/2) sin Φ`, from the first projection
  have hpc : -(p * cΓ) ≤ -cθ * (v + 1 / 2) * sφ := by
    have hid : s * (-cΓ) = -cθ * sΓ - sφ := by
      rw [hcΓ, hsΓ]; linear_combination (-sφ) * hsc
    set Q := s * v * sφ + (1 - cφ) / 2 with hQd
    have hQ0 : 0 ≤ Q := by
      have : 0 ≤ s * v * sφ := mul_nonneg (mul_nonneg hs0.le (by linarith)) hφs.le
      linarith
    have hQ : Q ≤ s * sφ * (v + 1 / 2) := by
      have : s * sφ * (v + 1 / 2) = s * v * sφ + s * sφ / 2 := by ring
      linarith
    have key : s * sΓ * (-(p * cΓ)) ≤ s * sΓ * (-cθ * (v + 1 / 2) * sφ) := by
      have e : s * sΓ * (-(p * cΓ)) = -(s * cΓ ^ 2) + (-cθ * sΓ - sφ) * Q := by
        rw [← hid]; linear_combination (-(s * cΓ)) * P1
      rw [e]
      have h1 : (-cθ * sΓ - sφ) * Q ≤ -cθ * sΓ * Q := by
        have e1 : (-cθ * sΓ - sφ) * Q = -cθ * sΓ * Q - sφ * Q := by ring
        linarith only [e1, mul_nonneg hφs.le hQ0]
      have h2 : -cθ * sΓ * Q ≤ -cθ * sΓ * (s * sφ * (v + 1 / 2)) :=
        mul_le_mul_of_nonneg_left hQ (mul_nonneg (by linarith) hsΓ0.le)
      have h3 : 0 ≤ s * cΓ ^ 2 := mul_nonneg hs0.le (sq_nonneg _)
      have e2 : s * sΓ * (-cθ * (v + 1 / 2) * sφ) = -cθ * sΓ * (s * sφ * (v + 1 / 2)) := by ring
      linarith only [h1, h2, h3, e2]
    exact le_of_mul_le_mul_left key (mul_pos hs0 hsΓ0)
  -- the main estimate `sλ (ℓ̇∗ - ξ∗)/s² ≤ s (v - 1) cos Φ`
  set X := 1 - 2 * dφ + dp with hXd
  have hX : s * lam * X ≤ s * (v - 1) := by
    have e : s * lam * X = (s * lam - 2 * sΓ) * dp + (s * (v - 1) * cφ +
        sφ * (1 / 2 + cθ + 2 * cθ * v + 2 * s * dv) + -(p * cΓ)) := by
      rw [hXd]; linear_combination P2 - 2 * Dl
    rw [e]
    have h1 : (s * lam - 2 * sΓ) * dp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [h2Γ]) hdp
    have hcv : cθ * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (by linarith)
    have h3 : sφ * (1 / 2 + cθ / 2 + cθ * v + 2 * s * dv) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hφs.le (by linarith only [hcv, hdv])
    have h4 : s * (v - 1) * cφ ≤ s * (v - 1) := by
      exact mul_le_of_le_one_right (mul_nonneg hs0.le (sub_nonneg.2 hv1)) hφ2
    have e3 : sφ * (1 / 2 + cθ + 2 * cθ * v + 2 * s * dv) = sφ * (1 / 2 + cθ / 2 + cθ * v + 2 * s * dv) +
        -cθ * (v + 1 / 2) * sφ * (-1) := by ring
    linarith only [h1, h3, h4, e3, hpc]
  -- conclude with `λ ≥ 1 + v`
  have hv0 : (1 + v) ≠ 0 := by linarith
  have e : (v - 1) / 2 / (1 + (v - 1) / 2) = (v - 1) / (1 + v) := by
    rw [show (1 : ℝ) + (v - 1) / 2 = (1 + v) / 2 by ring]
    field_simp
  rw [e, le_div_iff₀ (by linarith)]
  rcases le_or_gt 0 X with hX0 | hX0
  · have h1 : s * (1 + v) * X ≤ s * lam * X := mul_le_mul_of_nonneg_right hlam hX0
    have h2 : s * (X * (1 + v)) ≤ s * (v - 1) := by
      have : s * (X * (1 + v)) = s * (1 + v) * X := by ring
      linarith only [h1, hX, this]
    exact le_of_mul_le_mul_left h2 hs0
  · have : X * (1 + v) < 0 := mul_neg_of_neg_of_pos hX0 (by linarith)
    linarith

/-- A function vanishing near `0` has derivative `0` there. -/
theorem l1621_deriv_eq_zero_of_eventually {F : ℝ → ℝ} {D : ℝ} (hF : HasDerivAt F D 0)
    (h0 : ∀ᶠ t in 𝓝 (0 : ℝ), F t = 0) : D = 0 :=
  hF.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h0)

theorem l1621_tau_W {θ : ℝ} (h : θ ∈ AngW) : tan (θ / 2) * sin θ = 1 - cos θ :=
  FiveSofa.tan_half_mul_sin_eq (by linarith [pi_pos, h.1]) (by linarith [pi_pos, h.2])

/-- **The derivatives of the phase relations (16.4)** along a direction with `δθ = 1`. -/
theorem phase_derivs {p0 v : P} (hW : p0.1 ∈ AngW) (hv1 : v.1 = 1) :
    sin p0.1 + cos p0.1 * pP p0 + sin p0.1 * fderiv ℝ pP p0 v =
        cos p0.1 * p0.2.2.2 * sin p0.2.1 + sin p0.1 * v.2.2.2 * sin p0.2.1 +
          sin p0.1 * p0.2.2.2 * cos p0.2.1 * v.2.1 - sin p0.2.1 * v.2.1 / 2 ∧
      cos p0.1 * (1 + vP p0) + sin p0.1 * fderiv ℝ vP p0 v - sin p0.1 * pP p0 +
          cos p0.1 * fderiv ℝ pP p0 v =
        cos p0.1 * p0.2.2.2 * cos p0.2.1 + sin p0.1 * v.2.2.2 * cos p0.2.1 -
          sin p0.1 * p0.2.2.2 * sin p0.2.1 * v.2.1 - cos p0.2.1 * v.2.1 / 2 := by
  set ℓ : ℝ → P := fun t => p0 + t • v with hℓd
  have hℓ : HasDerivAt ℓ v 0 := by
    have h : HasDerivAt ℓ ((1 : ℝ) • v) 0 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p0
    rwa [one_smul] at h
  have hℓ0 : ℓ 0 = p0 := by simp [hℓd]
  have h1 : ∀ t, (ℓ t).1 = p0.1 + t * v.1 := fun t => by simp [hℓd]
  have h2 : ∀ t, (ℓ t).2.1 = p0.2.1 + t * v.2.1 := fun t => by simp [hℓd]
  have h4 : ∀ t, (ℓ t).2.2.2 = p0.2.2.2 + t * v.2.2.2 := fun t => by simp [hℓd]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ℓ t ∈ SP :=
    hℓ.continuousAt.preimage_mem_nhds (by rw [hℓ0]; exact isOpen_SP.mem_nhds hW)
  have hpd : DifferentiableAt ℝ pP p0 := by
    have : ContDiffOn ℝ 1 (fun p : P => sin p.1 * uP p) SP := (cd_sin cdP1).mul cd_uP
    exact (this.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ vP p0 :=
    (cd_vP.contDiffAt (isOpen_SP.mem_nhds hW)).differentiableAt (by norm_num)
  have hP : HasDerivAt (fun t => pP (ℓ t)) (fderiv ℝ pP p0 v) 0 :=
    hpd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have hV : HasDerivAt (fun t => vP (ℓ t)) (fderiv ℝ vP p0 v) 0 :=
    hvd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hℓ hℓ0.symm
  have hT : HasDerivAt (fun t : ℝ => p0.1 + t * v.1) 1 0 := by
    simpa [hv1] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p0.1
  have hΦ : HasDerivAt (fun t : ℝ => p0.2.1 + t * v.2.1) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p0.2.1
  have hΛ : HasDerivAt (fun t : ℝ => p0.2.2.2 + t * v.2.2.2) v.2.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2).const_add p0.2.2.2
  have hP0 : pP (ℓ 0) = pP p0 := by rw [hℓ0]
  have hV0 : vP (ℓ 0) = vP p0 := by rw [hℓ0]
  constructor
  · have hD := ((((hT.cos.neg).const_add (1 / 2)).add (hT.sin.mul hP)).sub
      (((hT.sin.mul hΛ).mul hΦ.sin).add (hΦ.cos.div_const 2)))
    have hz := l1621_deriv_eq_zero_of_eventually hD (by
      filter_upwards [hev] with t ht
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
      have hθt := SP_W _ ht
      have e := AngledSofa.Obtuse.PatternI.phaseA1955 (θ := (ℓ t).1) (φ := (ℓ t).2.1) (lam := (ℓ t).2.2.2)
        (sin_pos_W hθt).ne' (l1621_tau_W hθt)
      rw [h1, h2, h4] at e
      have e' : pP (ℓ t) = sin (p0.1 + t * v.1) * ((fI (p0.1 + t * v.1) (p0.2.2.2 + t * v.2.2.2)
          (p0.2.1 + t * v.2.1) - tan ((p0.1 + t * v.1) / 2)) / sin (p0.1 + t * v.1)) := by
        simp only [pP, uOf, h1, h2, h4]
      rw [e']
      linarith [e])
    simp only [Pi.mul_apply, zero_mul, add_zero, hP0, mul_one] at hz
    linarith [hz]
  · have hD := (((hT.sin.mul (hV.const_add 1)).sub ((hT.cos.neg).mul hP)).sub
      (((hT.sin.mul hΛ).mul hΦ.cos).sub (hΦ.sin.div_const 2)))
    have hz := l1621_deriv_eq_zero_of_eventually hD (by
      filter_upwards [hev] with t ht
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]
      have hθt := SP_W _ ht
      have e := AngledSofa.Obtuse.PatternI.phaseB1955 (θ := (ℓ t).1) (φ := (ℓ t).2.1) (lam := (ℓ t).2.2.2)
        (sin_pos_W hθt).ne' (l1621_tau_W hθt)
      rw [h1, h2, h4] at e
      have e' : pP (ℓ t) = sin (p0.1 + t * v.1) * ((fI (p0.1 + t * v.1) (p0.2.2.2 + t * v.2.2.2)
          (p0.2.1 + t * v.2.1) - tan ((p0.1 + t * v.1) / 2)) / sin (p0.1 + t * v.1)) := by
        simp only [pP, uOf, h1, h2, h4]
      have e'' : vP (ℓ t) = (gI (p0.1 + t * v.1) (p0.2.2.2 + t * v.2.2.2)
          (p0.2.1 + t * v.2.1) - tan ((p0.1 + t * v.1) / 2)) / sin (p0.1 + t * v.1) := by
        simp only [vP, vOf, h1, h2, h4]
      rw [e', e'']
      linarith [e])
    simp only [Pi.mul_apply, Pi.neg_apply, zero_mul, add_zero, hP0, hV0, mul_one] at hz
    linarith [hz]

/-- `1 - cos Φ ≤ s sin Φ` for `0 < Φ < π/3` and `s ≥ 0.93` (from `tan(Φ/2) < s`). -/
theorem l1621_half_angle {φ s : ℝ} (h0 : 0 < φ) (h1 : φ < π / 3) (hs : 0.93 ≤ s) :
    1 - cos φ ≤ s * sin φ := by
  set x := φ / 2 with hx
  have hx0 : 0 < x := by rw [hx]; linarith
  have hx1 : x < π / 6 := by rw [hx]; linarith
  have hsx : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith [pi_pos])
  have hcx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hsx2 : sin x < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hx1
  have hsc := sin_sq_add_cos_sq x
  have hφ : φ = 2 * x := by rw [hx]; ring
  have ec : cos φ = 1 - 2 * sin x ^ 2 := by rw [hφ, cos_two_mul]; linarith
  have es : sin φ = 2 * sin x * cos x := by rw [hφ, sin_two_mul]
  -- `sin x ≤ s cos x`
  have hc2 : 3 / 4 < cos x ^ 2 := by nlinarith
  have hkey : sin x ≤ s * cos x := by
    have h1 : 1 / 4 < (s * cos x) ^ 2 := by
      have : (0.93 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith
    have h2 : 0 < s * cos x := mul_pos (by linarith) hcx
    nlinarith
  rw [ec, es]
  nlinarith [mul_le_mul_of_nonneg_left hkey hsx.le]

/-- **The available length (16.23)**, from Lemma 16.2.1 (`ṗ < 0`) and the initial response
`SineMomentV`. -/
theorem phase1623_of (hL : Lem1621) (hSV : SineMomentV) : Phase1623 := by
  intro θ₀ c₀ v hd
  have hdp := (hL θ₀ c₀ v hd).1
  have hdv := hSV θ₀ c₀ v hd
  obtain ⟨hθ, hroot, -, hv1, -, -, -⟩ := hd
  have hW := Ico_sub_W hθ
  obtain ⟨hs, -, ha0, ha1, hπ, hθ₁⟩ := FiveSofa.trig_facts hθ
  obtain ⟨hD1, hD2⟩ := phase_derivs (p0 := (θ₀, c₀)) (v := v) hW hv1
  have hS := (FiveSofa.momentSetup_obtuse hθ hroot).1
  have hτ := l1621_tau_W hW
  have E1 := AngledSofa.Obtuse.PatternI.phaseA1955 (θ := θ₀) (φ := c₀.1) (lam := c₀.2.2)
    hs.ne' hτ
  have E2 := AngledSofa.Obtuse.PatternI.phaseB1955 (θ := θ₀) (φ := c₀.1) (lam := c₀.2.2)
    hs.ne' hτ
  obtain ⟨hφ0, hψ1, hψ2, -⟩ := hroot
  -- static facts at the root
  have hvY : FiveSofa.Y₁a θ₀ c₀.1 c₀.2.2 0 = vP (θ₀, c₀) := FiveSofa.Y₁a_zero
  have hpls := SetupO.p_le_sin hS
  have h2av := hS.two_av_lt
  have hsge := hS.s_ge
  have hu0 : 0 < uP (θ₀, c₀) := hS.u_pos
  rw [hvY] at hpls h2av
  have hL0 := hS.L_pos
  have hLπ := hS.L_lt
  have hsL0 : 0 < sin (θ₀ - c₀.2.1 - c₀.1) := sin_pos_of_pos_of_lt_pi hL0 (by linarith)
  have hsL1 : sin (θ₀ - c₀.2.1 - c₀.1) ≤ 1 := sin_le_one _
  have hsu : 0 < sin θ₀ * uP (θ₀, c₀) := mul_pos hs hu0
  have hpls' : sin θ₀ * uP (θ₀, c₀) ≤ (vP (θ₀, c₀) - 1) * sin (θ₀ - c₀.2.1 - c₀.1) := hpls
  have hv1' : 1 < vP (θ₀, c₀) := by
    by_contra h
    push_neg at h
    have : (vP (θ₀, c₀) - 1) * sin (θ₀ - c₀.2.1 - c₀.1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hsL0.le
    linarith
  have hvu : -cos θ₀ * uP (θ₀, c₀) ≤ vP (θ₀, c₀) - 1 := by
    have h1 : (vP (θ₀, c₀) - 1) * sin (θ₀ - c₀.2.1 - c₀.1) ≤ vP (θ₀, c₀) - 1 :=
      mul_le_of_le_one_right (by linarith) hsL1
    have h2 : -cos θ₀ * uP (θ₀, c₀) ≤ sin θ₀ * uP (θ₀, c₀) :=
      mul_le_mul_of_nonneg_right (by linarith) hu0.le
    linarith
  have hφ3 : c₀.1 < π / 3 := by linarith
  have hφs : 0 < sin c₀.1 := sin_pos_of_pos_of_lt_pi hφ0 (by linarith [pi_pos])
  have hφc : 0 < cos c₀.1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact phase1623_alg (s := sin θ₀) (cθ := cos θ₀) (sφ := sin c₀.1) (cφ := cos c₀.1)
    (lam := c₀.2.2) (p := pP (θ₀, c₀)) (u := uP (θ₀, c₀)) (v := vP (θ₀, c₀)) (dφ := v.2.1)
    (dlam := v.2.2.2) (dp := fderiv ℝ pP (θ₀, c₀) v) (dv := fderiv ℝ vP (θ₀, c₀) v)
    hsge (sin_sq_add_cos_sq θ₀) (by linarith) ha1 hφs hφc (sin_sq_add_cos_sq c₀.1)
    (cos_le_one _) (l1621_half_angle hφ0 hφ3 hsge) rfl hu0 hv1'.le hvu
    h2av E1 E2 hD1 hD2 hdp.le hdv

/-- **The available length (16.23)** (proof of Lemma 16.3.1). -/
theorem phase1623 : Phase1623 := phase1623_of lem1621 sineMomentV

end AngledSofa.FiveSofa.L1621
