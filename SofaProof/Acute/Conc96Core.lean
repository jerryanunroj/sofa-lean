import SofaProof.Acute.BalCrit
import Sofa.DirDerivQ
import Sofa.TangentCap

/-!
# The core term of `Q_θ` along Minkowski segments (Proposition 9.6.5, Lemma 9.3.3)

This file treats the core term `J(q_K|_I)` of `Q_θ` (Definition 9.5.1) along Minkowski
segments `K_λ = (1 − λ) K + λ K*`.

* Off a countable set (the times at which `σ_K` has an atom at `α(t)` or `β(t)`) the inner
  corner `q_K` is differentiable with derivative
  `q_K' = (g v_α + f v_β)/s − (v_α + v_β)/(1 + c)` (Lemma 7.1.1 with `g = g⁺`, `f = f⁺`),
  so `J(q_K|_{[p,q]}) = ½ ∫_p^q q_K × q_K'` with this explicit derivative (`innerD`).
* `q_K` and `q_K'` are affine along Minkowski segments (Lemma 9.1.2), so `λ ↦ J(q_{K_λ})` is
  a quadratic polynomial with mixed coefficient `cornB` (`curveJ_innerC_mix_expand`).
* **Lemma 9.3.3** in the form needed here (`cornB_sub_two_mul_curveJ`): integration by parts
  gives `cornB(K, K*) − 2J(q_K) = ∫ δq × q_K' dt + J(q_K, q_{K*})|_p^q`.
* **The core integrand of Proposition 9.6.5** (`cross_sub_innerD`):
  `δq × q_K' = G δa + F δb` with `G = (g − τ)/s`, `F = (f − τ)/s`.

The approach follows sofa-formal's `Sofa/DirDerivQ.lean` (R. Cao), Theorems 8.5.4 and 8.5.5,
but the computation is written from scratch for the angle `θ` in the moving frame `u_α, u_β`.
-/

noncomputable section

namespace AngledSofa.Acute.Conc96

open Real Set Sofa MeasureTheory Filter
open scoped RealInnerProductSpace Interval

variable {θ : ℝ} {K A B : Set ℝ²}

/-! ## The cross product -/

theorem cross_add_right (p q r : ℝ²) : Acute.cross p (q + r) = Acute.cross p q + Acute.cross p r := by
  simp only [Acute.cross, PiLp.add_apply]; ring

theorem cross_sub_right (p q r : ℝ²) : Acute.cross p (q - r) = Acute.cross p q - Acute.cross p r := by
  simp only [Acute.cross, PiLp.sub_apply]; ring

theorem cross_smul_right (p q : ℝ²) (c : ℝ) : Acute.cross p (c • q) = c * Acute.cross p q := by
  simp only [Acute.cross, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_add_left (p q r : ℝ²) : Acute.cross (p + q) r = Acute.cross p r + Acute.cross q r := by
  simp only [Acute.cross, PiLp.add_apply]; ring

theorem cross_sub_left (p q r : ℝ²) : Acute.cross (p - q) r = Acute.cross p r - Acute.cross q r := by
  simp only [Acute.cross, PiLp.sub_apply]; ring

theorem cross_smul_left (p q : ℝ²) (c : ℝ) : Acute.cross (c • p) q = c * Acute.cross p q := by
  simp only [Acute.cross, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_self (p : ℝ²) : Acute.cross p p = 0 := by
  simp only [Acute.cross]; ring

theorem cross_comm (p q : ℝ²) : Acute.cross p q = -Acute.cross q p := by
  simp only [Acute.cross]; ring

/-! ## The derivative of the inner corner -/

/-- The derivative of the inner corner off the atoms (Lemma 7.1.1, with `w' = (v_α + v_β)/(1+c)`):
`q_K'(t) = (g⁺(t) v_α + f⁺(t) v_β)/s − (v_α + v_β)/(1 + c)`. -/
def innerD (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  (sin θ)⁻¹ • (armGp θ K t • v (al θ t) + armFp θ K t • v (be t)) -
    (1 + cos θ)⁻¹ • (v (al θ t) + v (be t))

/-- The times at which `σ_K` has an atom at `α(t)` or at `β(t)`. -/
def excSet (θ : ℝ) (K : Set ℝ²) : Set ℝ :=
  {t | edgeLength K (al θ t) ≠ 0} ∪ {t | edgeLength K (be t) ≠ 0}

theorem countable_excSet (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    (excSet θ K).Countable := by
  have h := countable_edgeLength_ne_zero hK hne
  refine Countable.union ?_ ?_
  · exact h.preimage (add_left_injective (π / 2 - θ))
  · exact h.preimage (add_left_injective (π / 2))

theorem hasDerivAt_innerC (hθ : sin θ ≠ 0) (hK : IsCompact K) (hne : K.Nonempty) {t : ℝ}
    (ht : t ∉ excSet θ K) : HasDerivAt (innerC θ K) (innerD θ K t) t := by
  have h0a : edgeLength K (al θ t) = 0 := by
    by_contra h; exact ht (Or.inl h)
  have h0b : edgeLength K (be t) = 0 := by
    by_contra h; exact ht (Or.inr h)
  have hA : HasDerivAt (fun s => supportFn K (al θ s)) (edgeMax K (al θ t)) t :=
    (hasDerivAt_supportFn_of_edgeLength_eq_zero hK hne h0a).comp_add_const t (π / 2 - θ)
  have hB : HasDerivAt (fun s => supportFn K (be s)) (edgeMax K (be t)) t :=
    (hasDerivAt_supportFn_of_edgeLength_eq_zero hK hne h0b).comp_add_const t (π / 2)
  have hva : HasDerivAt (fun s => v (al θ s)) (-u (al θ t)) t :=
    (hasDerivAt_v (al θ t)).comp_add_const t (π / 2 - θ)
  have hvb : HasDerivAt (fun s => v (be s)) (-u (be t)) t :=
    (hasDerivAt_v (be t)).comp_add_const t (π / 2)
  have hua : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
    (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)
  have hub : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
    (hasDerivAt_u (be t)).comp_add_const t (π / 2)
  have hy := ((hB.smul hva).sub (hA.smul hvb)).const_smul (sin θ)⁻¹
  have hw := (hua.add hub).const_smul (1 + cos θ)⁻¹
  have hq : HasDerivAt (innerC θ K)
      ((sin θ)⁻¹ • ((supportFn K (be t) • -u (al θ t) + edgeMax K (be t) • v (al θ t)) -
        (supportFn K (al θ t) • -u (be t) + edgeMax K (al θ t) • v (be t))) -
        (1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) t := hy.sub hw
  refine hq.congr_deriv ?_
  rw [innerD]
  congr 2
  refine eq_of_inner_u_eq_two (a := al θ t) (b := be t)
    (by rw [show be t - al θ t = θ by simp only [al, be]; ring]; exact hθ) ?_ ?_
  · simp only [armGp, armFp, inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      inner_outerC_v_al hθ, inner_outerC_v_be hθ, inner_vtxP_v,
      inner_u_u, inner_v_u, inner_v_be_u_al, inner_u_be_u_al, RCLike.conj_to_real]
    field_simp
    ring
  · simp only [armGp, armFp, inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left,
      inner_outerC_v_al hθ, inner_outerC_v_be hθ, inner_vtxP_v,
      inner_u_u, inner_v_u, inner_v_al_u_be, inner_u_al_u_be, RCLike.conj_to_real]
    field_simp
    ring

theorem continuous_innerC (hK : IsCompact K) (hne : K.Nonempty) (θ : ℝ) :
    Continuous (innerC θ K) := by
  have h1 := SideLimit.continuous_outerC' hK hne θ
  have ha : Continuous fun t => u (al θ t) := continuous_u.comp (continuous_add_const _)
  have hb : Continuous fun t => u (be t) := continuous_u.comp (continuous_add_const _)
  have h2 : Continuous (wθ θ) := by
    have h := (ha.add hb).const_smul (1 + cos θ)⁻¹
    exact h
  exact h1.sub h2

/-- `J(q_K|_{[p,q]}) = ½ ∫_p^q q_K × q_K'` with the explicit derivative. -/
theorem curveJ_innerC_eq (hθ : sin θ ≠ 0) (hK : IsCompact K) (hne : K.Nonempty) (p q : ℝ) :
    curveJ (innerC θ K) p q = (1 / 2) * ∫ t in p..q, Acute.cross (innerC θ K t) (innerD θ K t) := by
  rw [curveJ]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_excSet hK hne θ).ae_notMem volume] with t ht _
  rw [(hasDerivAt_innerC hθ hK hne ht).deriv]

/-! ## Affinity along Minkowski segments (Lemma 9.1.2) -/

section Mix

variable (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsCompact B) (hBne : B.Nonempty)
  {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
include hA hAne hB hBne hl0 hl1

theorem outerC_mix (t : ℝ) :
    outerC θ (mix l A B) t = (1 - l) • outerC θ A t + l • outerC θ B t := by
  simp only [outerC, supportFn_mix hA hAne hB hBne hl0 hl1]
  module

theorem innerC_mix (t : ℝ) :
    innerC θ (mix l A B) t = (1 - l) • innerC θ A t + l • innerC θ B t := by
  simp only [innerC, outerC_mix hA hAne hB hBne hl0 hl1]
  module

theorem armGp_mix (t : ℝ) :
    armGp θ (mix l A B) t = (1 - l) * armGp θ A t + l * armGp θ B t := by
  simp only [armGp, outerC_mix hA hAne hB hBne hl0 hl1, vtxP_mix hA hAne hB hBne hl0 hl1,
    inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

theorem armFp_mix (t : ℝ) :
    armFp θ (mix l A B) t = (1 - l) * armFp θ A t + l * armFp θ B t := by
  simp only [armFp, outerC_mix hA hAne hB hBne hl0 hl1, vtxP_mix hA hAne hB hBne hl0 hl1,
    inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

theorem innerD_mix (t : ℝ) :
    innerD θ (mix l A B) t = (1 - l) • innerD θ A t + l • innerD θ B t := by
  simp only [innerD, armGp_mix hA hAne hB hBne hl0 hl1, armFp_mix hA hAne hB hBne hl0 hl1]
  module

end Mix

/-! ## Integrability -/

/-- `x × q_B'` in the frame: `x × q_B' = (g ⟪x, u_α⟫ + f ⟪x, u_β⟫)/s − (⟪x, u_α⟫ + ⟪x, u_β⟫)/(1+c)`. -/
theorem cross_innerD (x : ℝ²) (t : ℝ) :
    Acute.cross x (innerD θ B t) =
      (sin θ)⁻¹ * (armGp θ B t * ⟪x, u (al θ t)⟫ + armFp θ B t * ⟪x, u (be t)⟫) -
        (1 + cos θ)⁻¹ * (⟪x, u (al θ t)⟫ + ⟪x, u (be t)⟫) := by
  simp only [innerD, cross_sub_right, cross_add_right, cross_smul_right, cross_v]

theorem intervalIntegrable_cross_innerD (hθ : 0 < sin θ) (hB : IsCompact B) (hBne : B.Nonempty)
    {x : ℝ → ℝ²} (hx : Continuous x) (p q : ℝ) :
    IntervalIntegrable (fun t => Acute.cross (x t) (innerD θ B t)) volume p q := by
  obtain ⟨R, -, hR⟩ := exists_radius hB hBne
  have iG : IntervalIntegrable (armGp θ B) volume p q :=
    intervalIntegrable_of_bdd (SideLimit.measurable_armGp hB hBne θ)
      (abs_armGp_le hθ hB hBne hR) p q
  have iF : IntervalIntegrable (armFp θ B) volume p q :=
    intervalIntegrable_of_bdd (BalCrit.measurable_armFp hB hBne θ)
      (BalCrit.abs_armFp_le hθ hB hBne hR) p q
  have ca : Continuous fun t => ⟪x t, u (al θ t)⟫ :=
    hx.inner (continuous_u.comp (by unfold al; fun_prop))
  have cb : Continuous fun t => ⟪x t, u (be t)⟫ :=
    hx.inner (continuous_u.comp (by unfold be; fun_prop))
  simp only [cross_innerD]
  refine IntervalIntegrable.sub ?_ ((continuous_const.mul (ca.add cb)).intervalIntegrable p q)
  refine IntervalIntegrable.const_mul ?_ _
  refine IntervalIntegrable.add ?_ ?_
  · exact iG.mul_continuousOn ca.continuousOn
  · exact iF.mul_continuousOn cb.continuousOn

/-! ## The quadratic expansion of the core term -/

/-- The mixed coefficient of `J(q_K|_{[p,q]})`: `½ ∫_p^q (q_A × q_B' + q_B × q_A')`. -/
def cornB (θ : ℝ) (A B : Set ℝ²) (p q : ℝ) : ℝ :=
  (1 / 2) * ∫ t in p..q, (Acute.cross (innerC θ A t) (innerD θ B t) +
    Acute.cross (innerC θ B t) (innerD θ A t))

/-- **Lemma 9.1.2 for the core term** (quadraticity part of Proposition 9.6.1):
`J(q_{K_λ}) = (1−λ)² J(q_A) + λ(1−λ) B(q_A, q_B) + λ² J(q_B)`. -/
theorem curveJ_innerC_mix_expand (hθ : 0 < sin θ) (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (p q : ℝ) :
    curveJ (innerC θ (mix l A B)) p q =
      (1 - l) ^ 2 * curveJ (innerC θ A) p q + l * (1 - l) * cornB θ A B p q +
        l ^ 2 * curveJ (innerC θ B) p q := by
  have hM := isCompact_mix (l := l) hA hB
  have hMne := nonempty_mix (l := l) hAne hBne
  rw [curveJ_innerC_eq hθ.ne' hM hMne, curveJ_innerC_eq hθ.ne' hA hAne,
    curveJ_innerC_eq hθ.ne' hB hBne, cornB]
  have cA := continuous_innerC hA hAne θ
  have cB := continuous_innerC hB hBne θ
  have iAA := intervalIntegrable_cross_innerD hθ hA hAne cA p q
  have iBB := intervalIntegrable_cross_innerD hθ hB hBne cB p q
  have iAB := intervalIntegrable_cross_innerD hθ hB hBne cA p q
  have iBA := intervalIntegrable_cross_innerD hθ hA hAne cB p q
  have hpt : ∀ t, Acute.cross (innerC θ (mix l A B) t) (innerD θ (mix l A B) t) =
      (1 - l) ^ 2 * Acute.cross (innerC θ A t) (innerD θ A t) +
        l * (1 - l) * (Acute.cross (innerC θ A t) (innerD θ B t) +
          Acute.cross (innerC θ B t) (innerD θ A t)) +
        l ^ 2 * Acute.cross (innerC θ B t) (innerD θ B t) := fun t => by
    rw [innerC_mix hA hAne hB hBne hl0 hl1, innerD_mix hA hAne hB hBne hl0 hl1]
    simp only [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right]
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_add ((iAA.const_mul _).add ((iAB.add iBA).const_mul _))
      (iBB.const_mul _),
    intervalIntegral.integral_add (iAA.const_mul _) ((iAB.add iBA).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-! ## Lemma 9.3.3: the linear coefficient of the core term -/

theorem hasDerivAt_coord {x : ℝ → ℝ²} {x' : ℝ²} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin 2) :
    HasDerivAt (fun s => x s i) (x' i) t := by
  exact (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx

theorem continuous_coord {x : ℝ → ℝ²} (hx : Continuous x) (i : Fin 2) :
    Continuous (fun s => x s i) :=
  (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp hx

/-- **Lemma 9.3.3** (integration by parts for the core):
`B(q_A, q_B) − 2J(q_A) = ∫_p^q (q_B − q_A) × q_A' dt + J(q_A(q), q_B(q)) − J(q_A(p), q_B(p))`. -/
theorem cornB_sub_two_mul_curveJ (hθ : 0 < sin θ) (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) {p q : ℝ} (hpq : p ≤ q) :
    cornB θ A B p q - 2 * curveJ (innerC θ A) p q =
      (∫ t in p..q, Acute.cross (innerC θ B t - innerC θ A t) (innerD θ A t)) +
        (segJ (innerC θ A q) (innerC θ B q) - segJ (innerC θ A p) (innerC θ B p)) := by
  rw [curveJ_innerC_eq hθ.ne' hA hAne, cornB]
  have cA := continuous_innerC hA hAne θ
  have cB := continuous_innerC hB hBne θ
  have iAA := intervalIntegrable_cross_innerD hθ hA hAne cA p q
  have iBB := intervalIntegrable_cross_innerD hθ hB hBne cB p q
  have iAB := intervalIntegrable_cross_innerD hθ hB hBne cA p q
  have iBA := intervalIntegrable_cross_innerD hθ hA hAne cB p q
  -- the fundamental theorem of calculus for `q_A × q_B`, off a countable set
  have hS := (countable_excSet hA hAne θ).union (countable_excSet hB hBne θ)
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t => Acute.cross (innerC θ A t) (innerC θ B t))
    (fun t => Acute.cross (innerC θ A t) (innerD θ B t) -
      Acute.cross (innerC θ B t) (innerD θ A t)) hpq hS
    (by
      unfold Acute.cross
      exact (((continuous_coord cA 0).mul (continuous_coord cB 1)).sub
        ((continuous_coord cA 1).mul (continuous_coord cB 0))).continuousOn)
    (by
      intro t ht
      have htA : t ∉ excSet θ A := fun h => ht.2 (Or.inl h)
      have htB : t ∉ excSet θ B := fun h => ht.2 (Or.inr h)
      have dA := hasDerivAt_innerC hθ.ne' hA hAne htA
      have dB := hasDerivAt_innerC hθ.ne' hB hBne htB
      have h := ((hasDerivAt_coord dA 0).mul (hasDerivAt_coord dB 1)).sub
        ((hasDerivAt_coord dA 1).mul (hasDerivAt_coord dB 0))
      unfold Acute.cross
      convert h using 1
      · rfl
      · ring)
    (iAB.sub iBA)
  rw [intervalIntegral.integral_sub iAB iBA] at hFTC
  have hpt : ∀ t, Acute.cross (innerC θ B t - innerC θ A t) (innerD θ A t) =
      Acute.cross (innerC θ B t) (innerD θ A t) - Acute.cross (innerC θ A t) (innerD θ A t) :=
    fun t => cross_sub_left _ _ _
  simp only [hpt]
  rw [intervalIntegral.integral_sub iBA iAA, intervalIntegral.integral_add iAB iBA, segJ, segJ]
  linarith

/-! ## The core integrand of Proposition 9.6.5 -/

/-- **The identity (9.2)** used in Proposition 9.6.5: `δq × q_K' = G δa + F δb` with
`G = (g⁺ − τ)/s`, `F = (f⁺ − τ)/s`. -/
theorem cross_sub_innerD (hθ : 0 < sin θ) (hc : 0 < 1 + cos θ) (t : ℝ) :
    Acute.cross (innerC θ B t - innerC θ A t) (innerD θ A t) =
      capArmG θ A t * (supportFn B (al θ t) - supportFn A (al θ t)) +
        capArmF θ A t * (supportFn B (be t) - supportFn A (be t)) := by
  rw [cross_innerD]
  have e1 : ⟪innerC θ B t - innerC θ A t, u (al θ t)⟫ = supportFn B (al θ t) - supportFn A (al θ t) := by
    simp only [innerC, inner_sub_left, inner_outerC_u_al hθ.ne']; ring
  have e2 : ⟪innerC θ B t - innerC θ A t, u (be t)⟫ = supportFn B (be t) - supportFn A (be t) := by
    simp only [innerC, inner_sub_left, inner_outerC_u_be hθ.ne']; ring
  rw [e1, e2, capArmG, capArmF]
  have hτ := tan_half_mul_one_add_cos hθ.ne'
  have hτ' : tan (θ / 2) = sin θ / (1 + cos θ) := by
    field_simp; linarith
  rw [hτ']
  field_simp
  ring

end AngledSofa.Acute.Conc96
