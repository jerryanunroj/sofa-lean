import SofaProof.Acute.Arms

/-!
# Lemma 7.1.2 (Arm bounds), as printed

**Lemma 7.1.2** (Arm bounds). For both choices of contact, `0 ≤ f^±, g^± ≤ diam(K)/s`.

Here `f^±(t) = (y(t) − c^±_α(t)) · v_α` and `g^±(t) = (c^±_β(t) − y(t)) · v_β` are the arm
lengths of Section 7.1 (`Acute.armFp`, `armFm`, `armGp`, `armGm`), `y = y_K(t)` is the outer
corner and `c^±_γ(t) = v^±_K(γ(t))` are the contacts.

Section 7.1 states the contact formulas for every convex body `K` and `0 < ω ≤ θ < π`,
`t ∈ [0, ω]`. The proof below needs only that `K` is compact and nonempty and that
`sin θ > 0` (which holds for `0 < θ < π`); it holds for every real `t`. This is more general
than the printed statement, not weaker.

## Proof (as printed)

Project `c^±_β − c^±_α = f^± v_α + g^± v_β` onto `u_β` and `−u_α`. The projections are
`s f^±` and `s g^±`. They are nonnegative by the supporting inequalities, and each is at most
the length of the chord `|c^±_β − c^±_α| ≤ diam(K)`.

## Main statements

* `lem712_proj_f`, `lem712_proj_g`: the two projection identities.
* `lem712`: Lemma 7.1.2 for all four arm lengths.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-- The projection identity for the first arm: if `c_α` lies on the outer `α`-line through `y`,
then `((y − c_α) · v_α) s = (c_β − c_α) · u_β` for every `c_β` on the outer `β`-line. -/
theorem lem712_proj_f {y cα cβ : ℝ²} (t : ℝ) (hα : ⟪cα, u (al θ t)⟫ = ⟪y, u (al θ t)⟫)
    (hβ : ⟪cβ, u (be t)⟫ = ⟪y, u (be t)⟫) :
    ⟪y - cα, v (al θ t)⟫ * sin θ = ⟪cβ - cα, u (be t)⟫ := by
  have hdec := decomp_u_v (al θ t) (y - cα)
  have h0 : ⟪y - cα, u (al θ t)⟫ = 0 := by rw [inner_sub_left, hα, sub_self]
  rw [h0, zero_smul, zero_add] at hdec
  have hvu : ⟪v (al θ t), u (be t)⟫ = sin θ := by
    rw [inner_v_u_eq_sin]; congr 1; simp only [al, be]; ring
  have e : cβ - cα = (cβ - y) + (y - cα) := by abel
  rw [e, inner_add_left, inner_sub_left cβ y, hβ, sub_self, zero_add]
  conv_rhs => rw [hdec]
  rw [real_inner_smul_left, hvu]

/-- The projection identity for the second arm: if `c_β` lies on the outer `β`-line through
`y`, then `((c_β − y) · v_β) s = (c_α − c_β) · u_α` for every `c_α` on the outer `α`-line. -/
theorem lem712_proj_g {y cα cβ : ℝ²} (t : ℝ) (hα : ⟪cα, u (al θ t)⟫ = ⟪y, u (al θ t)⟫)
    (hβ : ⟪cβ, u (be t)⟫ = ⟪y, u (be t)⟫) :
    ⟪cβ - y, v (be t)⟫ * sin θ = ⟪cα - cβ, u (al θ t)⟫ := by
  have hdec := decomp_u_v (be t) (cβ - y)
  have h0 : ⟪cβ - y, u (be t)⟫ = 0 := by rw [inner_sub_left, hβ, sub_self]
  rw [h0, zero_smul, zero_add] at hdec
  have hvu : ⟪v (be t), u (al θ t)⟫ = -sin θ := by
    rw [inner_v_u_eq_sin, ← sin_neg]; congr 1; simp only [al, be]; ring
  have e : cα - cβ = (cα - y) - (cβ - y) := by abel
  have h1 : ⟪cα - y, u (al θ t)⟫ = 0 := by rw [inner_sub_left, hα, sub_self]
  rw [e, inner_sub_left (cα - y), h1, zero_sub]
  conv_rhs => rw [hdec]
  rw [real_inner_smul_left, hvu]
  ring

/-- The common estimate: a projection `(c' − c) · u_φ` with `c, c' ∈ K` and `c' · u_φ = h_K(φ)`
lies in `[0, diam K]`. -/
theorem lem712_proj_mem_Icc_diam (hK : IsCompact K) {c c' : ℝ²} (hc : c ∈ K) (hc' : c' ∈ K)
    {φ : ℝ} (hsupp : ⟪c', u φ⟫ = supportFn K φ) :
    0 ≤ ⟪c' - c, u φ⟫ ∧ ⟪c' - c, u φ⟫ ≤ Metric.diam K := by
  refine ⟨?_, ?_⟩
  · rw [inner_sub_left, hsupp]; linarith [le_supportFn hK hc φ]
  · calc ⟪c' - c, u φ⟫ ≤ ‖c' - c‖ * ‖u φ‖ := real_inner_le_norm _ _
      _ = dist c' c := by rw [norm_u, mul_one, dist_eq_norm]
      _ ≤ Metric.diam K := Metric.dist_le_diam_of_mem hK.isBounded hc' hc

/-- The bound for one choice of contacts. -/
theorem lem712_aux (hθ : 0 < sin θ) (hK : IsCompact K) {t : ℝ} {cα cβ : ℝ²}
    (hcα : cα ∈ K) (hcβ : cβ ∈ K) (hα : ⟪cα, u (al θ t)⟫ = supportFn K (al θ t))
    (hβ : ⟪cβ, u (be t)⟫ = supportFn K (be t)) :
    (0 ≤ ⟪outerC θ K t - cα, v (al θ t)⟫ ∧
        ⟪outerC θ K t - cα, v (al θ t)⟫ ≤ Metric.diam K / sin θ) ∧
      (0 ≤ ⟪cβ - outerC θ K t, v (be t)⟫ ∧
        ⟪cβ - outerC θ K t, v (be t)⟫ ≤ Metric.diam K / sin θ) := by
  have hα' : ⟪cα, u (al θ t)⟫ = ⟪outerC θ K t, u (al θ t)⟫ := by
    rw [hα, inner_outerC_u_al hθ.ne']
  have hβ' : ⟪cβ, u (be t)⟫ = ⟪outerC θ K t, u (be t)⟫ := by
    rw [hβ, inner_outerC_u_be hθ.ne']
  have hf := lem712_proj_f t hα' hβ'
  have hg := lem712_proj_g t hα' hβ'
  obtain ⟨hf0, hf1⟩ := lem712_proj_mem_Icc_diam hK hcα hcβ hβ
  obtain ⟨hg0, hg1⟩ := lem712_proj_mem_Icc_diam hK hcβ hcα hα
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra hneg; push Not at hneg; nlinarith
  · rw [le_div_iff₀ hθ]; linarith
  · by_contra hneg; push Not at hneg; nlinarith
  · rw [le_div_iff₀ hθ]; linarith

/-- **Lemma 7.1.2** (Arm bounds). For both choices of contact, `0 ≤ f^±, g^± ≤ diam(K)/s`.
Stated for every compact nonempty `K`, every `t` and every `θ` with `sin θ > 0` (in particular
for every convex body and `0 < θ < π`, as in Section 7.1). -/
theorem lem712 (hθ : 0 < sin θ) (hK : IsCompact K) (hne : K.Nonempty) (t : ℝ) :
    (0 ≤ armFp θ K t ∧ armFp θ K t ≤ Metric.diam K / sin θ) ∧
    (0 ≤ armFm θ K t ∧ armFm θ K t ≤ Metric.diam K / sin θ) ∧
    (0 ≤ armGp θ K t ∧ armGp θ K t ≤ Metric.diam K / sin θ) ∧
    (0 ≤ armGm θ K t ∧ armGm θ K t ≤ Metric.diam K / sin θ) := by
  have hP := lem712_aux hθ hK (vtxP_mem hK hne (al θ t)) (vtxP_mem hK hne (be t))
    (inner_vtxP_u K _) (inner_vtxP_u K _)
  have hM := lem712_aux hθ hK (vtxM_mem hK hne (al θ t)) (vtxM_mem hK hne (be t))
    (inner_vtxM_u K _) (inner_vtxM_u K _)
  exact ⟨hP.1, hM.1, hP.2, hM.2⟩

end AngledSofa.Paper
