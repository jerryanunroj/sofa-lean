import SofaProof.Paper.Ch16_L1621GFor
import SofaProof.Paper.Ch16L1622Main

/-!
# Lemma 16.2.1 (Variation with the angle), as printed

**Lemma 16.2.1.** At fixed lengths the two initial moments decrease with the angle and the final
height increases: `ṗ < 0`, `v̇ < 0`, `V̇ > 0` (16.12).

The setting is Section 16.2: `0 < L ≤ H_max = θ₂/2` and `0 ≤ d ≤ L`; the angle is
`θ ∈ [π/2, θ₂]`, `a = −cos θ`, `s = sin θ`, `k = a/s`. The moment solution at prescribed lengths
is `u = uSol`, `v = vSol`, `V = VSol` (`Ch16L1622Sol.lean`; it is the unique solution of the moment
equations by Lemma 16.1.1, `L1611.PrmW.unique`), and `p = s u`. A dot is `∂_k` at fixed `(L, d)`.

We prove the lemma for every `(L, d)` in this range, with derivatives in `θ`
(`lemma_16_2_1`) and in `k` (`lemma_16_2_1_k`). Since `k = −cot θ` and `dk/dθ = 1/s² > 0`, the
signs agree. The proof is the printed one:

* the moments and their solution are `C¹` in `θ` (`Ch16_L1621GSmooth.lean`);
* `y = ∂_θ Y` solves `y' = k y + f_∗/s²` with `f_∗ = R − e^{-kx} ṗ/2` before the cut and
  `f_∗ = Y − a` after it, its sine moment vanishes and its cosine moment is `ṗ`
  (`Ch16_L1621GVar.lean`, `Ch16_L1621GFor.lean`);
* `R ≥ Y − a` by (16.13) and `u + a < 1/2`, and `Y ≥ V > 2/3 > a` (Lemma 16.1.2), so `R > 0`;
* the response argument `Paper.L1621Cut.lem1621_cut_core` then gives `ṗ < 0`, `y(0) < 0 < y(L)`.

## Main results

* `L1621G.lemma_16_2_1`: **Lemma 16.2.1**, in `θ`.
* `L1621G.lemma_16_2_1_k`: **Lemma 16.2.1**, in `k`.
* `L1621G.var_data`: the data of the proof (the variation, its equation, its moments), reused for
  Lemma 16.3.1.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1621G

open Real Set Filter Topology intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622 AngledSofa.Paper.L1621Cut

variable {L d : ℝ}

/-- The angle range and the length range put `θ` in the open set `Ud L d`. -/
theorem mem_Ud {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) : θ ∈ Ud L d := by
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans_lt ObtuseFive.θ₂_lt_two_pi_div_three
  refine ⟨⟨⟨by linarith [pi_pos, hθ.1], by linarith [pi_pos]⟩, trivial⟩, ?_⟩
  exact ((prm_of hθ hL0 hL).Mden_pos hd).ne'

theorem L_le_pi_of (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) : L ≤ π := by
  have := θ₂_lt_two; linarith [pi_gt_three]

/-- **`u + a < 1/2`** (proof of Lemma 16.2.1, `a(u + a) ≤ a/2`), for every cut. -/
theorem u_add_a_lt' {a s u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂) :
    u + a < 1 / 2 := by
  have hu := h.u_le
  have hk := kL_lt h.L_pos h.L_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have h1 : u * (1 + a) ≤ kL L := (le_div_iff₀ (by linarith)).mp hu
  have h2 : (u + a) * (1 + a) < 1 / 2 * (1 + a) := by nlinarith
  exact lt_of_mul_lt_mul_right h2 (by linarith)

/-- **The data of the proof of Lemma 16.2.1** at `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max`, `0 ≤ d ≤ L`:
with `y₁ = ∂_θ Y₁`, `y₂ = ∂_θ Y₂`, `κ = k = a/s` and `ṗ = ∂_θ(s u)`,
`y₁' = κ y₁ + (R − e^{-κx} ṗ/2)/s²`, `y₂' = κ y₂ + (Y₂ − a)/s²`, `y₁(d) = y₂(d)`,
`Y₁ − a ≤ R` on `[0, d]`, `Y − a > 0` on `[0, L]`, the sine moment of `y` vanishes and its cosine
moment is `ṗ`; `y₁(0) = v̇`, `y₂(L) = V̇`. -/
theorem var_data {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    HasDerivAt (pT L d) (cos θ * uT L d θ + sin θ * deriv (uT L d) θ) θ ∧
    HasDerivAt (vT L d) (dYA1 L d θ 0) θ ∧ HasDerivAt (VT L d) (dYA2 L d θ L) θ ∧
    (∀ x, HasDerivAt (dYA1 L d θ)
      (-cos θ / sin θ * dYA1 L d θ x +
        (RA L d θ x - exp (-(-cos θ / sin θ) * x) *
          (cos θ * uT L d θ + sin θ * deriv (uT L d) θ) / 2) / sin θ ^ 2) x) ∧
    (∀ x, HasDerivAt (dYA2 L d θ)
      (-cos θ / sin θ * dYA2 L d θ x + (YA2 L d θ x - -cos θ) / sin θ ^ 2) x) ∧
    dYA1 L d θ d = dYA2 L d θ d ∧
    (∀ x ∈ Icc 0 d, YA1 L d θ x - -cos θ ≤ RA L d θ x) ∧
    (∀ x ∈ Icc 0 d, 0 < YA1 L d θ x - -cos θ) ∧ (∀ x ∈ Icc d L, 0 < YA2 L d θ x - -cos θ) ∧
    (∫ x in (0 : ℝ)..d, dYA1 L d θ x * sin x) + ∫ x in d..L, dYA2 L d θ x * sin x = 0 ∧
    (∫ x in (0 : ℝ)..d, dYA1 L d θ x * cos x) + ∫ x in d..L, dYA2 L d θ x * cos x =
      cos θ * uT L d θ + sin θ * deriv (uT L d) θ := by
  have hLπ := L_le_pi_of hL0 hL
  have hU := mem_Ud hθ hL0 hL hd
  have h := prm_of hθ hL0 hL
  have hM := h.setup hd
  have hs := h.s_pos
  have hv : HasDerivAt (vT L d) (dYA1 L d θ 0) θ := by
    rw [dYA1_zero]; exact hasDerivAt_vT hL0 hLπ hU
  have hV : HasDerivAt (VT L d) (dYA2 L d θ L) θ := by
    rw [dYA2_L hL0 hLπ hU]; exact hasDerivAt_VT hL0 hLπ hU
  have hYV : ∀ x ∈ Icc 0 L, 2 / 3 < pw d (YA1 L d θ) (YA2 L d θ) x := fun x hx =>
    lt_of_lt_of_le hM.V_gt (hM.V_le hx)
  have ha := h.a_lt
  have hu0 := h.uSol_pos hd
  have hua := u_add_a_lt' hM
  refine ⟨hasDerivAt_pT hL0 hLπ hU, hv, hV, hasDerivAt_dYA1_R hL0 hLπ hU,
    hasDerivAt_dYA2_x hL0 hLπ hU, dYA_junction, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, dY_sine hL0 hLπ hU, dY_cosine hL0 hLπ hU⟩
  · have hX : uT L d θ ≤ XA L d θ x := by
      have := hM.X_mono le_rfl hx.1 (hx.2.trans (hd.2.trans (by linarith [h.L_le])))
      rwa [hM.X_zero] at this
    exact R_ge hs h.a_nonneg hx.1 hu0.le hX hua
  · have := hYV x ⟨hx.1, hx.2.trans hd.2⟩
    rw [show pw d (YA1 L d θ) (YA2 L d θ) x = YA1 L d θ x from MomentSetup.pw_of_le hx.2] at this
    show 0 < YA1 L d θ x - -cos θ
    linarith
  · have := hYV x ⟨hd.1.trans hx.1, hx.2⟩
    rw [show pw d (YA1 L d θ) (YA2 L d θ) x = YA2 L d θ x from hM.pw_of_ge hx.1] at this
    show 0 < YA2 L d θ x - -cos θ
    linarith

/-- **Lemma 16.2.1 (Variation with the angle).** Let `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max = θ₂/2`
and `0 ≤ d ≤ L`. At fixed lengths `(L, d)`, the initial moment `p = s u`, the initial height `v`
and the final height `V` of the moment solution (`uSol`, `vSol`, `VSol` with `a = −cos θ`,
`s = sin θ`) are differentiable in the angle, and `ṗ < 0`, `v̇ < 0`, `V̇ > 0` (16.12). (Here the
derivatives are in `θ`; see `lemma_16_2_1_k` for `k`.) -/
theorem lemma_16_2_1 {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    ∃ dp dv dV : ℝ, HasDerivAt (fun t => sin t * uSol (-cos t) (sin t) L d) dp θ ∧
      HasDerivAt (fun t => vSol (-cos t) (sin t) L d) dv θ ∧
      HasDerivAt (fun t => VSol (-cos t) (sin t) L d) dV θ ∧ dp < 0 ∧ dv < 0 ∧ 0 < dV := by
  obtain ⟨hp, hv, hV, hy₁, hy₂, hj, hR, hY1, hY2, hsine, hcos⟩ := var_data hθ hL0 hL hd
  have h := prm_of hθ hL0 hL
  have hs := h.s_pos
  have hLπ := L_le_pi_of hL0 hL
  have hD : 1 - cos L < 2 * sin θ ^ 2 := by
    have h1 := one_sub_sq_div_two_le_cos (x := L)
    have h2 : L ^ 2 ≤ 0.966 ^ 2 := pow_le_pow_left₀ hL0.le h.L_le 2
    have h3 := h.s_ge
    nlinarith
  have hU := mem_Ud hθ hL0 hL hd
  have hRc : Continuous (RA L d θ) := continuous_RA hs.ne'
  have hR₂c : Continuous fun x => YA2 L d θ x - -cos θ :=
    (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_YA2_x (L := L) (d := d) hs.ne' x).continuousAt).sub continuous_const
  obtain ⟨hdp, h0, hL'⟩ := lem1621_cut_core (κ := -cos θ / sin θ) (s := sin θ) (R₁ := RA L d θ)
    (R₂ := fun x => YA2 L d θ x - -cos θ) h.k_nonneg hs hL0 h.L_lt_pi hd.1 hd.2 hD hRc hR₂c
    hy₁ hy₂ hj (fun x hx => lt_of_lt_of_le (hY1 x hx) (hR x hx)) hY2 hsine hcos
  exact ⟨_, _, _, hp, hv, hV, hdp, h0, hL'⟩

/-- **Lemma 16.2.1 in the paper's coordinate `k`.** With `θ(k) = π/2 + arctan k` (so that
`k = −cot θ = a/s`), for `k ≥ 0` with `θ(k) ≤ θ₂`, `0 < L ≤ H_max` and `0 ≤ d ≤ L`, the
`k`-derivatives of `p`, `v`, `V` at fixed lengths satisfy `ṗ < 0`, `v̇ < 0`, `V̇ > 0`. -/
theorem lemma_16_2_1_k {k : ℝ} (hk0 : 0 ≤ k) (hk : π / 2 + arctan k ≤ θ₂) (hL0 : 0 < L)
    (hL : L ≤ θ₂ / 2) (hd : d ∈ Icc 0 L) :
    ∃ dp dv dV : ℝ,
      HasDerivAt (fun k => sin (π / 2 + arctan k) *
        uSol (-cos (π / 2 + arctan k)) (sin (π / 2 + arctan k)) L d) dp k ∧
      HasDerivAt (fun k => vSol (-cos (π / 2 + arctan k)) (sin (π / 2 + arctan k)) L d) dv k ∧
      HasDerivAt (fun k => VSol (-cos (π / 2 + arctan k)) (sin (π / 2 + arctan k)) L d) dV k ∧
      dp < 0 ∧ dv < 0 ∧ 0 < dV := by
  have hθ : π / 2 + arctan k ∈ Icc (π / 2) θ₂ :=
    ⟨by linarith [arctan_nonneg.mpr hk0], hk⟩
  obtain ⟨dp, dv, dV, hp, hv, hV, h1, h2, h3⟩ := lemma_16_2_1 hθ hL0 hL hd
  have hθk : HasDerivAt (fun k => π / 2 + arctan k) (1 / (1 + k ^ 2)) k :=
    (hasDerivAt_arctan k).const_add _
  have hpos : 0 < 1 / (1 + k ^ 2) := by positivity
  have e1 := hp.comp k hθk
  have e2 := hv.comp k hθk
  have e3 := hV.comp k hθk
  exact ⟨dp * (1 / (1 + k ^ 2)), dv * (1 / (1 + k ^ 2)), dV * (1 / (1 + k ^ 2)),
    e1, e2, e3, mul_neg_of_neg_of_pos h1 hpos, mul_neg_of_neg_of_pos h2 hpos, mul_pos h3 hpos⟩

/-- In the coordinate `θ(k) = π/2 + arctan k`, the paper's `k` is `a/s = −cos θ/sin θ`. -/
theorem k_eq_of_arctan (k : ℝ) :
    -cos (π / 2 + arctan k) / sin (π / 2 + arctan k) = k := by
  rw [add_comm, cos_add_pi_div_two, sin_add_pi_div_two, neg_neg, ← tan_eq_sin_div_cos,
    tan_arctan]

end AngledSofa.Paper.L1621G
