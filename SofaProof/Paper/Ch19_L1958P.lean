import SofaProof.Obtuse.PatternI.S1957Kern
import SofaProof.Paper.Ch21_T2121

/-!
# Lemma 19.5.8 (Comparison of the wall and arm integrals), as printed

"Let `F, G` be nonnegative absolutely continuous functions satisfying (19.12) on `[r, r + h]`,
where `0 < h ≤ H`. With the weights just defined,
`∫₀¹ (B_h − E_h)⁺ dy < ∫₀¹ min(1, G(r + hy)) E_h(y) dy`."

Here `s = sin θ`, `u = |c| = |cos θ|`, `λ = u/s` (`lam θ`), (19.12) is
`sF' + uF ≥ (1 + min(1, G))/2` and `−sG' + uG ≥ (1 + min(1, F))/2` a.e. on `[r, r + h]`, and the
weights of the proof of Proposition 19.5.7 are `B_h(y) = sin(hy)/sin h`,
`E_h(y) = e^{−λhz}` with `z = 1 − y`. The length `H` is the core length of Lemma 19.5.5:
the statement holds for every `H` with the conclusions of Lemma 19.5.5 (`HFacts1955 θ H`),
and in particular for the reference core `H = max(H₀, θ − 2φ_G)` (`lemma_19_5_8_ref`).
The angle range is that of Section 19.5, `π/2 < θ ≤ θc`.

The repository's `Kernel1958 θ` (proved by `S1957.kernel1958`) is the same inequality in the
variable `x = hy`, multiplied by `h sin h`, for an abstract lower bound `Γ` with the reinforced
estimates (19.13). Here `Γ(x) = G(r + x)` and (19.13) comes from (19.12) by Lemma 19.5.6
(`S1957.arms_reinforced`); then we rescale.

## Main results

* `Ch19L1958P.lemma_19_5_8_x`: the inequality in the variable `x = hy`, for `F, G`.
* `Ch19L1958P.lemma_19_5_8`: **Lemma 19.5.8**, as printed.
* `Ch19L1958P.lemma_19_5_8_ref`: the same with the reference core length `H = max(H₀, θ − 2φ_G)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19L1958P

open Real Set MeasureTheory intervalIntegral AngledSofa.Obtuse.PatternI.S1957

variable {θ : ℝ}

/-- Lemma 19.5.8 in the variable `x = hy`, multiplied by `h sin h`:
`∫₀ʰ (sin x − sin h · e^{−λ(h−x)})⁺ dx < ∫₀ʰ sin h · e^{−λ(h−x)} · min(1, G(r + x)) dx`. -/
theorem lemma_19_5_8_x (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) {H h r : ℝ} (hH : HFacts1955 θ H)
    (hh0 : 0 < h) (hhH : h ≤ H) {F G : ℝ → ℝ}
    (acF : AbsolutelyContinuousOnInterval F r (r + h))
    (acG : AbsolutelyContinuousOnInterval G r (r + h))
    (nn : ∀ t ∈ Icc r (r + h), 0 ≤ F t ∧ 0 ≤ G t)
    (dF : ∀ᵐ t, t ∈ Ioo r (r + h) →
      (1 + min 1 (G t)) / 2 ≤ sin θ * deriv F t + |cos θ| * F t)
    (dG : ∀ᵐ t, t ∈ Ioo r (r + h) →
      (1 + min 1 (F t)) / 2 ≤ -(sin θ * deriv G t) + |cos θ| * G t) :
    ∫ x in (0 : ℝ)..h, max (sin x - sin h * exp (-lam θ * (h - x))) 0 <
      ∫ x in (0 : ℝ)..h, sin h * exp (-lam θ * (h - x)) * min 1 (G (r + x)) := by
  have hθπ : θ < π := hθc.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hs : 0 < sin θ := sin_pos_of_obtuse hθ1 hθπ
  have hc : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ1 (by linarith [pi_pos])
  have hcu : |cos θ| = -cos θ := abs_of_neg hc
  rw [hcu] at dF dG
  refine kernel1958 θ hθ1 hθc H h hH hh0 hhH (fun x => G (r + x)) ?_ ?_
  · refine acG.continuousOn.comp (Continuous.continuousOn (by fun_prop)) ?_
    intro x hx
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro σ hσ0 hσ1 hw x hx
    have hA : ArmHyp F G r h (sin θ) (-cos θ) σ :=
      ⟨hs, by linarith, hh0.le, hσ0, hσ1, acF, acG, nn, dF, dG⟩
    have h1 := (arms_reinforced hA hw x hx).1
    have hW1 : 0 ≤ Wsig σ (sin θ) (-cos θ) (h - x) :=
      wsig_nonneg hσ0 hA.hs hA.hu (by linarith [hx.2])
    have hW2 : 0 ≤ Wsig σ (sin θ) (-cos θ) x := wsig_nonneg hσ0 hA.hs hA.hu hx.1
    have hd : 0 < 1 - Wsig σ (sin θ) (-cos θ) h / 2 := by linarith
    refine le_trans ?_ h1
    exact le_mul_of_one_le_right (div_nonneg hW1 hd.le) (by linarith)

/-- `h < π` for `h ≤ H` (Lemma 19.5.5 gives `H − H₀ ≤ δ/4`). -/
theorem lt_pi_of_hFacts (hθπ : θ < π) {H h : ℝ} (hH : HFacts1955 θ H) (hhH : h ≤ H) :
    h < π := by
  have h1 := hH.2.1
  have h2 : min ((|cos θ| / sin θ) ^ 2) (θ - π / 2) ≤ θ - π / 2 := min_le_right _ _
  linarith [pi_pos]

/-- **Lemma 19.5.8** (Comparison of the wall and arm integrals), as printed, for
`π/2 < θ ≤ θc`: let `F, G` be nonnegative absolutely continuous functions satisfying (19.12)
on `[r, r + h]` (with `s = sin θ`, `u = |cos θ|`), where `0 < h ≤ H` and `H` is a core length
with the conclusions of Lemma 19.5.5. With `B_h(y) = sin(hy)/sin h` and
`E_h(y) = e^{−λh(1−y)}`, `λ = u/s`,
`∫₀¹ (B_h − E_h)⁺ dy < ∫₀¹ min(1, G(r + hy)) E_h(y) dy`. -/
theorem lemma_19_5_8 (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) {H h r : ℝ} (hH : HFacts1955 θ H)
    (hh0 : 0 < h) (hhH : h ≤ H) {F G : ℝ → ℝ}
    (acF : AbsolutelyContinuousOnInterval F r (r + h))
    (acG : AbsolutelyContinuousOnInterval G r (r + h))
    (nn : ∀ t ∈ Icc r (r + h), 0 ≤ F t ∧ 0 ≤ G t)
    (dF : ∀ᵐ t, t ∈ Ioo r (r + h) →
      (1 + min 1 (G t)) / 2 ≤ sin θ * deriv F t + |cos θ| * F t)
    (dG : ∀ᵐ t, t ∈ Ioo r (r + h) →
      (1 + min 1 (F t)) / 2 ≤ -(sin θ * deriv G t) + |cos θ| * G t) :
    ∫ y in (0 : ℝ)..1, max (sin (h * y) / sin h - exp (-(lam θ * h * (1 - y)))) 0 <
      ∫ y in (0 : ℝ)..1, min 1 (G (r + h * y)) * exp (-(lam θ * h * (1 - y))) := by
  have hθπ : θ < π := hθc.trans_lt (θc_lt_θq.trans θq_lt_pi)
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi hh0 (lt_pi_of_hFacts hθπ hH hhH)
  have key := lemma_19_5_8_x hθ1 hθc hH hh0 hhH acF acG nn dF dG
  set f : ℝ → ℝ := fun x => max (sin x - sin h * exp (-lam θ * (h - x))) 0 with hf
  set g : ℝ → ℝ := fun x => sin h * exp (-lam θ * (h - x)) * min 1 (G (r + x)) with hg
  have hL : ∫ y in (0 : ℝ)..1, max (sin (h * y) / sin h - exp (-(lam θ * h * (1 - y)))) 0 =
      (sin h)⁻¹ * (h⁻¹ * ∫ x in (0 : ℝ)..h, f x) := by
    have e1 : ∀ y : ℝ, max (sin (h * y) / sin h - exp (-(lam θ * h * (1 - y)))) 0 =
        (sin h)⁻¹ * f (h * y) := by
      intro y
      simp only [hf]
      rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hsh.le), mul_zero]
      congr 1
      rw [show -lam θ * (h - h * y) = -(lam θ * h * (1 - y)) by ring]
      field_simp
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left f hh0.ne',
      mul_zero, mul_one, smul_eq_mul]
  have hR : ∫ y in (0 : ℝ)..1, min 1 (G (r + h * y)) * exp (-(lam θ * h * (1 - y))) =
      (sin h)⁻¹ * (h⁻¹ * ∫ x in (0 : ℝ)..h, g x) := by
    have e1 : ∀ y : ℝ, min 1 (G (r + h * y)) * exp (-(lam θ * h * (1 - y))) =
        (sin h)⁻¹ * g (h * y) := by
      intro y
      simp only [hg]
      rw [show -lam θ * (h - h * y) = -(lam θ * h * (1 - y)) by ring]
      field_simp
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hh0.ne',
      mul_zero, mul_one, smul_eq_mul]
  rw [hL, hR]
  have hk : 0 < (sin h)⁻¹ * h⁻¹ := mul_pos (inv_pos.2 hsh) (inv_pos.2 hh0)
  rw [← mul_assoc, ← mul_assoc]
  exact mul_lt_mul_of_pos_left key hk

open AngledSofa.Obtuse.Ch21T in
/-- **Lemma 19.5.8** with the reference core length `H = max(H₀, θ − 2φ_G)`, `H₀ = π/2`, of
Lemma 19.5.5 (proved for `π/2 < θ ≤ θc`, `rest.phiGFacts`). -/
theorem lemma_19_5_8_ref (hθ1 : π / 2 < θ) (hθc : θ ≤ θc) {h r : ℝ}
    (hh0 : 0 < h) (hhH : h ≤ max (π / 2) (θ - 2 * phiG θ)) {F G : ℝ → ℝ}
    (acF : AbsolutelyContinuousOnInterval F r (r + h))
    (acG : AbsolutelyContinuousOnInterval G r (r + h))
    (nn : ∀ t ∈ Icc r (r + h), 0 ≤ F t ∧ 0 ≤ G t)
    (dF : ∀ᵐ t, t ∈ Ioo r (r + h) →
      (1 + min 1 (G t)) / 2 ≤ sin θ * deriv F t + |cos θ| * F t)
    (dG : ∀ᵐ t, t ∈ Ioo r (r + h) →
      (1 + min 1 (F t)) / 2 ≤ -(sin θ * deriv G t) + |cos θ| * G t) :
    ∫ y in (0 : ℝ)..1, max (sin (h * y) / sin h - exp (-(lam θ * h * (1 - y)))) 0 <
      ∫ y in (0 : ℝ)..1, min 1 (G (r + h * y)) * exp (-(lam θ * h * (1 - y))) :=
  lemma_19_5_8 hθ1 hθc (rest.phiGFacts θ hθ1 hθc).2.2.1 hh0 hhH acF acG nn dF dG

end AngledSofa.Obtuse.PatternI.Ch19L1958P
