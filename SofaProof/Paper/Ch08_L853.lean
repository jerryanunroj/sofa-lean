import SofaProof.Paper.Ch08_T813Cap

/-!
# Lemma 8.5.3 (Inner walls do not re-enter), as printed

Let `0 < θ < π/2`, `K_θ` the cap of Proposition 8.4.1 (`cap841K θ θ`) and `q = q_{K_θ}` its
corner path (`Acute.innerC θ (cap841K θ θ)`).

**Lemma 8.5.3.** Put `E = e^{θ cot θ}`. For `0 ≤ t ≤ t' ≤ θ` let `Γ(t, t') = (q(t') − q(t)) · u_β(t)`.
Then `Γ ≥ 0` throughout this triangle if and only if `E ≥ 1 + 2c − c²`. Otherwise `Γ(t, θ) < 0`
for all sufficiently small `t > 0`. In either case `q₂(t') = Γ(0, t') ≥ 0`.

## Main statements

* `lemma853_innerC`: the corner path of `K_θ` in the coordinates of `SofaProof/OnePhase/`:
  `q_{K_θ}(t) = (Q₁(t) − τ, Q₂(t))` on `[0, θ]` (the one-phase files use the frame translated by
  `(τ, 0)`, `t813cap_eq`);
* `lemma853_gamma_eq`: `Γ(t, t') = (q(t') − y(t)) · u_β(t) + 1` in those coordinates;
* `lemma853`: **Lemma 8.5.3** as printed: the equivalence, the re-entry for small `t > 0` when
  `E < 1 + 2c − c²`, and the unconditional `q₂(t') = Γ(0, t') ≥ 0`.

The sufficient direction is `OnePhase.bval_Q_ge` (`OnePhase/Reentry.lean`, through Lemmas 8.5.1
and 8.5.2); the re-entry is the sign of `H'(0) = (E − (1 + 2c − c²))/(s c)` for
`H(t) = Γ(t, θ)` (`OnePhase.H_eq`), as in the printed proof; `q₂ ≥ 0` is `OnePhase.Q2_nonneg`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa Filter Topology
open AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-- `Γ(t, t') = (q(t') − q(t)) · u_β(t)` for the corner path `q` of `K_θ` (Lemma 8.5.3). -/
def gamma853 (θ t t' : ℝ) : ℝ :=
  ⟪innerC θ (cap841K θ θ) t' - innerC θ (cap841K θ θ) t, u (be t)⟫

/-- The corner path of `K_θ` is the one-phase corner path translated by `(−τ, 0)`. -/
theorem lemma853_innerC (h0 : 0 < θ) (h1 : θ < π / 2) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    innerC θ (cap841K θ θ) t = !₂[OnePhase.Q1 θ t - tan (θ / 2), OnePhase.Q2 θ t] := by
  have hs := (cap841_sin_pos h1 h0 le_rfl).ne'
  have h := thm813_innerC h0 h1 ht
  rw [t813cap_eq h0 h1, innerC, t813cap_outerC_translate (cap841_isCompact h1 h0 le_rfl)
    (cap841_nonempty h1 h0 le_rfl) hs] at h
  have e : innerC θ (cap841K θ θ) t =
      !₂[OnePhase.Q1 θ t, OnePhase.Q2 θ t] - !₂[tan (θ / 2), 0] := by
    rw [← h, innerC]; abel
  rw [e]
  ext i; fin_cases i <;> simp

/-- `Γ(t, t') = (q(t') − y(t)) · u_β(t) + 1` in the one-phase coordinates. -/
theorem lemma853_gamma_eq (h0 : 0 < θ) (h1 : θ < π / 2) {t t' : ℝ} (ht : t ∈ Icc 0 θ)
    (ht' : t' ∈ Icc 0 θ) :
    gamma853 θ t t' = OnePhase.bval θ t (OnePhase.Q1 θ t') (OnePhase.Q2 θ t') + 1 := by
  have e := OnePhase.bval_Q_self θ t
  rw [gamma853, lemma853_innerC h0 h1 ht, lemma853_innerC h0 h1 ht', inner_u_be]
  simp only [PiLp.sub_apply]
  simp only [OnePhase.bval] at e ⊢
  simp
  linear_combination -e

/-- **Lemma 8.5.3** (inner walls do not re-enter), as printed. Let `0 < θ < π/2`,
`E = e^{θ cot θ}`, `c = cos θ`, and `Γ(t, t') = (q(t') − q(t)) · u_β(t)` for the corner path `q`
of `K_θ`. Then
1. `Γ(t, t') ≥ 0` for all `0 ≤ t ≤ t' ≤ θ` if and only if `E ≥ 1 + 2c − c²`;
2. otherwise `Γ(t, θ) < 0` for all sufficiently small `t > 0`;
3. in either case `q₂(t') = Γ(0, t') ≥ 0` for `t' ∈ [0, θ]`. -/
theorem lemma853 (h0 : 0 < θ) (h1 : θ < π / 2) :
    ((∀ t t', 0 ≤ t → t ≤ t' → t' ≤ θ → 0 ≤ gamma853 θ t t') ↔
        1 + 2 * cos θ - cos θ ^ 2 ≤ exp (θ * (cos θ / sin θ))) ∧
      (exp (θ * (cos θ / sin θ)) < 1 + 2 * cos θ - cos θ ^ 2 →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), gamma853 θ t θ < 0) ∧
      ∀ t' ∈ Icc 0 θ, (innerC θ (cap841K θ θ) t') 1 = gamma853 θ 0 t' ∧
        0 ≤ (innerC θ (cap841K θ θ) t') 1 := by
  have hs := OnePhase.sin_pos_of_acute h0 h1
  have hc := OnePhase.cos_pos_of_acute h0 h1
  have hEq : exp (θ * (cos θ / sin θ)) = exp (cos θ / sin θ * θ) := by rw [mul_comm]
  -- the re-entry
  have hre : exp (θ * (cos θ / sin θ)) < 1 + 2 * cos θ - cos θ ^ 2 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), gamma853 θ t θ < 0 := by
    intro hlt
    have hneg : OnePhase.H' θ 0 < 0 := by
      have e : OnePhase.H' θ 0 =
          (exp (cos θ / sin θ * θ) - (1 + 2 * cos θ - cos θ ^ 2)) / (cos θ * sin θ) := by
        simp only [OnePhase.H', OnePhase.B, mul_zero, exp_zero, sin_zero, cos_zero, mul_one,
          add_zero]
        field_simp
        ring
      rw [e]
      exact div_neg_of_neg_of_pos (by linarith [hEq ▸ hlt]) (by positivity)
    have hsl := hasDerivAt_iff_tendsto_slope.mp (OnePhase.hasDerivAt_H θ 0)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (OnePhase.H θ) 0 t < 0 :=
      (hsl.mono_left (nhdsWithin_mono _ fun t (ht : t ∈ Ioi (0 : ℝ)) => ht.ne')).eventually
        (gt_mem_nhds hneg)
    filter_upwards [h2, self_mem_nhdsWithin, Ioo_mem_nhdsGT h0] with t hst ht htθ
    rw [slope_def_field, OnePhase.H_zero hc.ne', sub_zero, sub_zero] at hst
    have hH : OnePhase.H θ t < 0 := by
      by_contra hc'
      exact absurd hst (not_lt.mpr (div_nonneg (not_lt.mp hc') (le_of_lt ht)))
    rw [lemma853_gamma_eq h0 h1 (Ioo_subset_Icc_self htθ) ⟨h0.le, le_rfl⟩,
      OnePhase.H_eq hs.ne' hc.ne']
    exact hH
  refine ⟨⟨fun hΓ => ?_, fun hE t t' ht htt' ht'θ => ?_⟩, hre, fun t' ht' => ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨t, hneg, ht⟩ := ((hre hlt).and (Ioo_mem_nhdsGT h0)).exists
    exact absurd (hΓ t θ ht.1.le ht.2.le le_rfl) (not_le.mpr hneg)
  · rw [hEq] at hE
    have htm : t ∈ Icc 0 θ := ⟨ht, htt'.trans ht'θ⟩
    rw [lemma853_gamma_eq h0 h1 htm ⟨ht.trans htt', ht'θ⟩]
    linarith [OnePhase.bval_Q_ge h0 h1 hE htm ⟨htt', ht'θ⟩]
  · have hq := lemma853_innerC h0 h1 ht'
    have hq0 := lemma853_innerC h0 h1 ⟨le_rfl, h0.le⟩
    refine ⟨?_, ?_⟩
    · rw [gamma853, inner_u_be_zero, PiLp.sub_apply, hq, hq0]
      simp [OnePhase.Q2_zero hc.ne']
    · rw [hq]
      simpa using OnePhase.Q2_nonneg h0 h1 ht'

end AngledSofa.Paper
