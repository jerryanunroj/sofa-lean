import SofaProof.Acute.NicheArea
import SofaProof.Acute.MaxCap
import SofaProof.OnePhase.Main
import SofaProof.PhiStar
import SofaProof.Acute.Width
import SofaProof.Acute.Injectivity
import SofaProof.FiveSofa.Area
import SofaProof.FiveSofa.Connected
import SofaProof.FiveSofa.PhiBound

/-!
# The Part II assembly: the upper bounds of Chapter 12

This file proves the two upper bounds that `AngledSofa.AcuteBoundsBelow` needs, from the open
Part II interface statements, which are taken as hypotheses.

* `CurvBounds.wi` (Remark 7.4.4): the curvature bounds `f, g ≥ 1/s` of Theorem 7.4.3 imply the
  weak injectivity condition (WI) of Definition 8.1.1.
* `CurvBounds.injCond` (Section 12.1(b)): the curvature bounds give (I1) and (I2) of
  Definition 9.4.1 (Proposition 7.3.2, Theorem 7.4.3, `τ < 1/s`).
* `oneUpper_of` (Section 12.1(a)): for `0 < θ ≤ φ*`, `μ(θ) = A₁(θ)`.
* `fiveUpper_of` (Section 12.1(b)): for `φ* < θ < π/2`, `μ(θ) = |G_θ|`.
-/

noncomputable section
namespace AngledSofa.Acute
open Real MeasureTheory Set Sofa
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- The derivative of the hallway offset `w(t) = (u_α + u_β)/(1 + c)`. -/
theorem hasDerivAt_wθ (t : ℝ) :
    HasDerivAt (wθ θ) ((1 + cos θ)⁻¹ • (v (al θ t) + v (be t))) t := by
  have h1 : HasDerivAt (fun s => u (al θ s)) (v (al θ t)) t :=
    (hasDerivAt_u (al θ t)).comp_add_const t (π / 2 - θ)
  have h2 : HasDerivAt (fun s => u (be s)) (v (be t)) t :=
    (hasDerivAt_u (be t)).comp_add_const t (π / 2)
  exact (h1.add h2).const_smul (1 + cos θ)⁻¹

/-- **Remark 7.4.4**: the curvature bounds `f, g ≥ 1/s` imply (WI), since
`q₁' = −(g cos(θ − t) + f cos t)/s + (cos(θ − t) + cos t)/(1 + c)` and `1/s² ≥ 1/(1 + c)`. -/
theorem CurvBounds.wi (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (h : CurvBounds θ θ K) : WIθ θ θ K := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ1⟩
  set D : ℝ → ℝ := fun t =>
    -((sin θ)⁻¹ * (armGp θ K t * sin (al θ t) + armFm θ K t * sin (be t))) +
      (1 + cos θ)⁻¹ * (sin (al θ t) + sin (be t)) with hD
  have hq : ∀ t ∈ Icc 0 θ,
      HasDerivWithinAt (fun s => innerC θ K s 0) (D t) (Icc 0 θ) t := by
    intro t ht
    have := ((h.hasDerivWithinAt_outerC t ht).sub (hasDerivAt_wθ (θ := θ) t).hasDerivWithinAt).inner
      (𝕜 := ℝ) (hasDerivWithinAt_const t (Icc 0 θ) (u 0))
    have e : (fun s => innerC θ K s 0) = fun s => ⟪(outerC θ K - wθ θ) s, u 0⟫ :=
      funext fun s => (inner_u_zero _).symm
    rw [e]
    refine this.congr_deriv ?_
    rw [inner_zero_right, zero_add, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_v_u_eq_sin, inner_v_u_eq_sin]
    simp only [zero_sub, sin_neg, RCLike.conj_to_real, hD]
    ring
  have hD0 : ∀ t ∈ Icc 0 θ, D t ≤ 0 := by
    intro t ht
    have hA : 0 ≤ sin (al θ t) := by
      rw [al, show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, sin_pi_div_two_sub]
      exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.2], by linarith [ht.1]⟩
    have hB : 0 ≤ sin (be t) := by
      rw [be, sin_add_pi_div_two]
      exact cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, ht.1], by linarith [ht.2]⟩
    set k := (sin θ)⁻¹
    set m := (1 + cos θ)⁻¹
    have hk : 0 < k := inv_pos.2 hs
    have hf : k ≤ armFm θ K t := by simpa only [k, one_div] using h.f_ge t ht
    have hg : k ≤ armGp θ K t := by simpa only [k, one_div] using h.g_ge t ht
    have hm : m ≤ k * k := by
      have h1c : 0 < 1 + cos θ := by linarith
      have hss : sin θ ^ 2 ≤ 1 + cos θ := by nlinarith [sin_sq_add_cos_sq θ]
      rw [← mul_inv, ← sq]
      exact inv_anti₀ (by positivity) hss
    have e1 : k * k * sin (al θ t) ≤ k * (armGp θ K t * sin (al θ t)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hA) hk.le
    have e2 : k * k * sin (be t) ≤ k * (armFm θ K t * sin (be t)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hB) hk.le
    have e3 : m * (sin (al θ t) + sin (be t)) ≤ k * k * (sin (al θ t) + sin (be t)) :=
      mul_le_mul_of_nonneg_right hm (add_nonneg hA hB)
    simp only [hD]
    rw [mul_add k]
    linarith
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 θ)
    (fun t ht => (hq t ht).continuousWithinAt)
    (fun t ht => (hq t (interior_subset ht)).mono interior_subset)
    (fun t ht => hD0 t (interior_subset ht))

/-- **Section 12.1(a)** (the one-phase regime): for `0 < θ ≤ φ*`, `μ(θ) = A₁(θ)`. A balanced
maximum θ-cap `K*` exists (Theorem 6.6.3(a)); it satisfies `f, g ≥ 1/s` (Theorem 6.5.4,
Proposition 7.3.2 and Theorem 7.4.3, `thm743_of`), hence (WI) (Remark 7.4.4). So
`μ(θ) ≤ A(K*)` (Theorem 11.3.1) `≤ Q(K*)` (Theorem 8.1.2(b)) `≤ A₁(θ)` (Theorem 8.1.2(a)), and
`A₁(θ) = |S_θ| ≤ μ(θ)` (Theorem 8.1.3). -/
theorem oneUpper_of (h654 : Thm654) (h732 : Prop732) (hle : SofaConstantLeArea) :
    ∀ θ : ℝ, 0 < θ → θ ≤ φStar → sofaConstant θ = ENNReal.ofReal (A₁ θ) := by
  intro θ h0 h1
  have hlt : θ < π / 2 := h1.trans_lt φStar_lt_pi_div_two'
  obtain ⟨K, hK⟩ := thm663a θ θ (setup_self h0 hlt.le)
  have hcb := hK.curvBounds h654 (thm743_of h732) (setup_self h0 hlt.le)
  have hwi := hcb.wi h0 hlt.le
  have hA : areaθ θ θ K ≤ A₁ θ :=
    (thm812b θ K h0 hlt hcb.isCap hwi).trans (thm812a θ K h0 hlt hcb.isCap)
  refine le_antisymm ((hle θ K h0 hlt.le hK).trans (ENNReal.ofReal_le_ofReal hA)) ?_
  obtain ⟨⟨m, hm⟩, hv⟩ := OnePhase.onePhaseSofa_spec θ h0 h1
  rw [← hv]
  exact le_iSup₂ (α := ENNReal) (onePhaseSofa θ) ⟨m, hm⟩

/-- The curvature bounds imply the injectivity condition (I1), (I2) of Definition 9.4.1:
(I1) by the absolute continuity of Proposition 7.3.2, (I2) by `f, g > 1/s ≥ τ` on `(0, θ)`
(Theorem 7.4.3). -/
theorem CurvBounds.injCond (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (h : CurvBounds θ θ K) :
    InjCond θ K where
  noAtoms ψ hψ := by
    rw [sigmaK_singleton h.isCap.isCompact h.isCap.nonempty]
    rcases hψ with hψ | hψ
    · have ht : ψ - (π / 2 - θ) ∈ Ico 0 θ := by
        simp only [al, mem_Ico] at hψ ⊢; constructor <;> linarith [hψ.1, hψ.2]
      have := h.edgeLength_al ht
      rw [show al θ (ψ - (π / 2 - θ)) = ψ by simp only [al]; ring] at this
      rw [this, ENNReal.ofReal_zero]
    · have ht : ψ - π / 2 ∈ Ioc 0 θ := by
        simp only [be, mem_Ioc] at hψ ⊢; constructor <;> linarith [hψ.1, hψ.2]
      have := h.edgeLength_be ht
      rw [show be (ψ - π / 2) = ψ by simp only [be]; ring] at this
      rw [this, ENNReal.ofReal_zero]
  f_gt t ht := by
    rw [h.armFp_eq_armFm ⟨ht.1.le, ht.2⟩]
    exact (tan_half_le_inv_sin hθ0 hθ1).trans_lt (h.f_gt t ⟨ht.1, ht.2.le⟩)
  g_gt t ht := (tan_half_le_inv_sin hθ0 hθ1).trans_lt (h.g_gt t ⟨ht.1.le, ht.2⟩)

/-- **Section 12.1(b)** (the five-phase regime): for `φ* < θ < π/2` and the five-phase constants,
`μ(θ) = |G_θ|`. A balanced maximum θ-cap `K*` (Theorem 6.6.3(a)) has `N(K*) ⊆ K*`
(Theorem 6.6.3(b)) and lies in `K^i_θ`: (I1), (I2) by Proposition 7.3.2 and Theorem 7.4.3, and
(W) by Proposition 10.3.1(a) (`prop1031a`), since `|K*| ≥ A(K*) ≥ H(θ)` (Theorem 6.6.3(c),
Lemma 5.6.1) and (W-bal) holds (Proposition A.4.3). Its triple lies in `L_θ` (Theorem 9.4.7), so
`μ(θ) ≤ A(K*)` (Theorem 11.3.1) `≤ Q_θ(K*, B_{K*}, D_{K*})` (Theorem 9.5.4)
`≤ Q_θ(K, B_K, D_K) = |G_θ|` (Theorem 10.4.1) `≤ μ(θ)` (`G_θ` is a moving sofa). -/
theorem fiveUpper_of (h654 : Thm654) (h732 : Prop732) (hle : SofaConstantLeArea)
    (h561 : Lemma561Cap) (hA43 : PropA43) (h947 : Thm947) (h954 : Thm954)
    (hmax : Thm1041Max) (hval : Thm1041Value) :
    ∀ θ : ℝ, φStar < θ → θ < π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
      sofaConstant θ = volume (fivePhaseSofa θ φ ψ lam) := by
  intro θ h0 h1 φ ψ lam hs
  have hθ0 : 0 < θ := φStar_pos'.trans h0
  have hset := setup_self hθ0 h1.le
  obtain ⟨K, hK⟩ := thm663a θ θ hset
  have hcb := hK.curvBounds h654 (thm743_of h732) hset
  have hN := thm663b θ θ K hset hK
  have hφ0 : 0 < φ := hs.1
  have hφ1 : φ < θ / 2 := hs.2.1.trans hs.2.2.1
  have hwidth : WidthCond θ φ K := by
    by_contra hnot
    have hvol := prop1031a θ φ K hθ0 h1.le hφ0 hφ1 hcb.isCap hnot
    obtain ⟨K', hK', -, hH⟩ := h561 θ hθ0 h1.le
    have e1 := thm663c θ θ K K' hset hK hK'
    have e2 : areaθ θ θ K ≤ (volume K).toReal := sub_le_self _ ENNReal.toReal_nonneg
    have e3 := hA43 θ h0 h1.le φ ψ lam hs
    linarith
  have hinj : IsInjCapθ θ φ K := ⟨hcb.isCap, hcb.injCond hθ0 h1.le, hwidth⟩
  have hT := h947 θ φ K hθ0 h1.le hφ0 hφ1 hinj hN
  have hAQ := h954 θ φ K hθ0 h1.le hφ0 hφ1 hinj hN
  have hQ := hmax θ h0 h1.le φ ψ lam hs K _ _ hT
  have hV := hval θ h0 h1.le φ ψ lam hs
  have hH := FiveSofa.fiveHeight_of_spec θ h0 h1 φ ψ lam hs
  have hfin : volume (fivePhaseSofa θ φ ψ lam) ≠ ∞ := by
    rw [FiveSofa.volume_fivePhaseSofa hθ0 h1 hs hH]; exact ENNReal.ofReal_ne_top
  refine le_antisymm ?_ ?_
  · refine (hle θ K hθ0 h1.le hK).trans ?_
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hAQ.trans (hQ.trans hV.le))
  · obtain ⟨m, hm⟩ := FiveSofa.fivePhaseSofa_isMovingSofa hθ0 h1 hs hH
    exact le_iSup₂ (α := ℝ≥0∞) (fivePhaseSofa θ φ ψ lam) ⟨m, hm⟩

end AngledSofa.Acute
