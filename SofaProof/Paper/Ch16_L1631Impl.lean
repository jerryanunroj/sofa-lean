import Mathlib
import SofaProof.Paper.Ch16L1622Phase

/-!
# Lemma 16.3.1, the moving cut: two calculus lemmas

* `differentiableAt_phiOf₂`: the closed form of the phase angle of (16.4) is differentiable
  in the data, over any normed space (the one-variable version is
  `Paper.L1622.differentiableAt_phiOf`).
* `implicit_hasDerivWithinAt`: the derivative of an implicitly defined function. If
  `Λ(θ, c(θ)) = 0` on a set `S`, `c` is continuous within `S` at `θ₀`, and `Λ` is differentiable
  at `(θ₀, c(θ₀))` with `∂_d Λ ≠ 0`, then `c' = −∂_θ Λ/∂_d Λ` within `S`. This is the chain
  rule along the moving cut of Lemma 16.3.1 (`d' = ℓ/(1 + 2Φ_d)`).
-/

noncomputable section

namespace AngledSofa.Paper.L1631G

open Real Set Filter Topology Asymptotics AngledSofa.Paper.L1622

/-- The phase angle is differentiable in the data, over any normed space. -/
theorem differentiableAt_phiOf₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → ℝ} {q : E} (hA : DifferentiableAt ℝ A q)
    (hB : DifferentiableAt ℝ B q) (hA1 : 1 / 2 ≤ A q) (hB0 : 0 < B q) :
    DifferentiableAt ℝ (fun q => phiOf (A q) (B q)) q := by
  have hA0 : A q ≠ 0 := by intro h; rw [h] at hA1; linarith
  have hsq0 : 0 < A q ^ 2 + B q ^ 2 := by positivity
  have hρ : A q < √(A q ^ 2 + B q ^ 2) := by
    rw [lt_sqrt (by linarith)]; nlinarith
  have hsq : DifferentiableAt ℝ (fun q => √(A q ^ 2 + B q ^ 2)) q :=
    ((hA.pow 2).add (hB.pow 2)).sqrt hsq0.ne'
  have hin : DifferentiableAt ℝ (fun q => 1 / (2 * √(A q ^ 2 + B q ^ 2))) q := by
    have := (hsq.const_mul 2).inv (by positivity)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
  have harc : DifferentiableAt ℝ arccos (1 / (2 * √(A q ^ 2 + B q ^ 2))) := by
    rw [differentiableAt_arccos]
    constructor
    · have : 0 < 1 / (2 * √(A q ^ 2 + B q ^ 2)) := by positivity
      linarith
    · have : 1 / (2 * √(A q ^ 2 + B q ^ 2)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      exact this.ne
  have h1 := DifferentiableAt.comp (g := arccos)
    (f := fun q => 1 / (2 * √(A q ^ 2 + B q ^ 2))) q harc hin
  have hBA : DifferentiableAt ℝ (fun q => B q / A q) q := by
    have h := hB.mul (hA.inv hA0)
    have e : (fun q => B q / A q) = fun q => B q * (A q)⁻¹ := by
      funext x; rw [div_eq_mul_inv]
    rw [e]; exact h
  have h2 := (differentiable_arctan _).comp q hBA
  exact h1.sub h2

/-- **The derivative of an implicitly defined function.** If `Λ(θ, c(θ)) = 0` for `θ ∈ S`
(including `θ₀`), `c` is continuous within `S` at `θ₀`, and `Λ` has derivative `Λ'` at
`(θ₀, c(θ₀))` with `Λ'(0, 1) ≠ 0`, then `c` has derivative `−Λ'(1, 0)/Λ'(0, 1)` within `S`. -/
theorem implicit_hasDerivWithinAt {Λ : ℝ × ℝ → ℝ} {Λ' : ℝ × ℝ →L[ℝ] ℝ} {c : ℝ → ℝ}
    {S : Set ℝ} {θ₀ : ℝ} (hΛ : HasFDerivAt Λ Λ' (θ₀, c θ₀)) (hβ : Λ' (0, 1) ≠ 0)
    (hc : ContinuousWithinAt c S θ₀) (hz : ∀ θ ∈ S, Λ (θ, c θ) = 0) (hz0 : Λ (θ₀, c θ₀) = 0) :
    HasDerivWithinAt c (-(Λ' (1, 0)) / Λ' (0, 1)) S θ₀ := by
  set α := Λ' (1, 0) with hα
  set β := Λ' (0, 1) with hβdef
  set D := -α / β with hD
  have hlin : ∀ h e : ℝ, Λ' (h, e) = α * h + β * e := fun h e => by
    have : ((h, e) : ℝ × ℝ) = h • ((1 : ℝ), (0 : ℝ)) + e • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hα, hβdef]; ring
  have hβD : ∀ h e : ℝ, α * h + β * e = β * (e - D * h) := fun h e => by
    rw [hD]; field_simp; ring
  have hg : Tendsto (fun θ => ((θ, c θ) : ℝ × ℝ)) (𝓝[S] θ₀) (𝓝 (θ₀, c θ₀)) :=
    (continuousWithinAt_id.prodMk hc).tendsto
  have ho := hΛ.isLittleO.comp_tendsto hg
  rw [hasDerivWithinAt_iff_isLittleO, isLittleO_iff]
  rw [isLittleO_iff] at ho
  intro ε hε
  have hβ0 : 0 < |β| := abs_pos.mpr hβ
  set δ := min (1 / 2) (ε / (2 * (1 + |D|))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (1 + |D|)) := min_le_right _ _
  filter_upwards [ho (mul_pos hδ0 hβ0), self_mem_nhdsWithin] with θ hθ hθS
  simp only [Function.comp_apply, hz θ hθS, hz0, sub_zero, zero_sub, norm_neg,
    Prod.mk_sub_mk, hlin, hβD, norm_mul, Real.norm_eq_abs] at hθ
  set h := θ - θ₀ with hh
  set e := c θ - c θ₀ with he
  have hnorm : ‖((h, e) : ℝ × ℝ)‖ ≤ |h| + |e| := by
    rw [Prod.norm_def]
    simp only [Real.norm_eq_abs]
    exact max_le (by linarith [abs_nonneg e]) (by linarith [abs_nonneg h])
  have k1 : |e - D * h| ≤ δ * (|h| + |e|) := by
    have := hθ.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    rw [mul_comm δ |β|, mul_assoc] at this
    exact le_of_mul_le_mul_left this hβ0
  have k2 : |e| ≤ |D| * |h| + |e - D * h| := by
    have := abs_add_le (D * h) (e - D * h)
    rw [abs_mul] at this
    calc |e| = |D * h + (e - D * h)| := by ring_nf
      _ ≤ _ := this
  have k3 : |e - D * h| ≤ 2 * δ * (1 + |D|) * |h| := by
    have : (1 - δ) * |e - D * h| ≤ δ * (1 + |D|) * |h| := by nlinarith [abs_nonneg h]
    nlinarith [abs_nonneg (e - D * h), abs_nonneg h, abs_nonneg D]
  have k4 : 2 * δ * (1 + |D|) ≤ ε := by
    have h1 : 0 < 2 * (1 + |D|) := by positivity
    have := (le_div_iff₀ h1).mp hδ2
    linarith
  simp only [Real.norm_eq_abs, smul_eq_mul]
  calc |e - h * D| = |e - D * h| := by ring_nf
    _ ≤ 2 * δ * (1 + |D|) * |h| := k3
    _ ≤ ε * |h| := mul_le_mul_of_nonneg_right k4 (abs_nonneg h)

end AngledSofa.Paper.L1631G
