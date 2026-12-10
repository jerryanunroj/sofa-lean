import SofaProof.Obtuse.PartialII.PsiKMode

/-!
# Theorem 17.7.3 for a partial turn: the splitting and the closed curves

* `psiK_eq_integral`: `Ψ_ϰ(y) = ∫₀^ϰ F(y) − 𝒯(x₀, x₁)`.
* `integral_splitK`: `∫ F(y) = ∫ F(η) + ∫ F(y_e)` for `η = y − y_e` vanishing at both ends; the
  cross term is the derivative of `(3/2) y_e × η − η · p`, since `p' = 3 R y_e'`.
* `integral_extend`: extending `η` by zero to `[0, γ]` does not change local integrals.
* `psiK_closed_nonpos`: `Ψ_ϰ(η) ≤ 0` for `η` vanishing at both ends (Lemma 17.7.1 applied to the
  extension by zero).
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set MeasureTheory intervalIntegral Filter Topology

namespace PartialQ

open Concavity

variable {θ ε : ℝ}

theorem bm_FintL {L : ℝ} {y1 y2 : ℝ → ℝ} (h1 : LipI L y1) (h2 : LipI L y2) :
    BM L (Fint θ y1 y2) := by
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM L f := fun f hf => BM.of_continuous hf
  exact ((((BM.of_lip h1).mul (BM.deriv h2)).sub ((BM.of_lip h2).mul (BM.deriv h1))).const_mul
    _).sub (((((((BM.deriv h1).mul (bc _ (by fun_prop))).sub ((BM.deriv h2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2))).const_mul _)

/-- `Ψ_ϰ(y) = ∫₀^ϰ F(y) − 𝒯(x₀, x₁)`. -/
theorem psiK_eq_integral (hκ : 0 ≤ π - θ - ε) {y1 y2 : ℝ → ℝ} (h1 : LipI (π - θ - ε) y1)
    (h2 : LipI (π - θ - ε) y2) :
    PsiK θ ε y1 y2 = (∫ t in (0 : ℝ)..(π - θ - ε), Fint θ y1 y2 t) -
      tipCost θ ε (y1 0) (y1 (π - θ - ε) * cos ε - y2 (π - θ - ε) * sin ε) := by
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ - ε) f := fun f hf => BM.of_continuous hf
  have bA : BM (π - θ - ε) fun t => y1 t * deriv y2 t - y2 t * deriv y1 t :=
    ((BM.of_lip h1).mul (BM.deriv h2)).sub ((BM.of_lip h2).mul (BM.deriv h1))
  have bK : BM (π - θ - ε) fun t => (deriv y1 t * sin (θ + t) - deriv y2 t * cos (θ + t)) ^ 2 +
      (deriv y1 t * sin t - deriv y2 t * cos t) ^ 2 :=
    ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub ((BM.deriv h2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv h1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv h2).mul (bc _ (by fun_prop)))).pow 2)
  rw [PsiK]
  congr 1
  simp only [Fint]
  rw [intervalIntegral.integral_sub ((bA.ii hκ).const_mul _) ((bK.ii hκ).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- **The splitting** `y = y_e + η` (proof of Theorem 17.7.3): if `η = y − y_e` vanishes at both
ends, the cross term integrates to zero, since it is the derivative of
`(3/2) y_e × η − η · p` (`p' = 3 R y_e'`). -/
theorem integral_splitK (h : Teardrop.Angle θ) {L : ℝ} (hL : 0 ≤ L) (P P2 x0 : ℝ)
    {y1 y2 : ℝ → ℝ} (h1 : LipI L y1) (h2 : LipI L y2)
    (z10 : y1 0 - YK1 θ ε P P2 x0 0 = 0) (z20 : y2 0 - YK2 θ ε P P2 0 = 0)
    (z1L : y1 L - YK1 θ ε P P2 x0 L = 0) (z2L : y2 L - YK2 θ ε P P2 L = 0) :
    ∫ t in (0 : ℝ)..L, Fint θ y1 y2 t =
      (∫ t in (0 : ℝ)..L, Fint θ (fun t => y1 t - YK1 θ ε P P2 x0 t)
        (fun t => y2 t - YK2 θ ε P P2 t) t) +
      ∫ t in (0 : ℝ)..L, Fint θ (YK1 θ ε P P2 x0) (YK2 θ ε P P2) t := by
  set Y1 := YK1 θ ε P P2 x0 with hY1
  set Y2 := YK2 θ ε P P2 with hY2
  set v1 := vK1 θ ε P P2 with hv1
  set v2 := vK2 θ ε P P2 with hv2
  set η1 : ℝ → ℝ := fun t => y1 t - Y1 t with hη1
  set η2 : ℝ → ℝ := fun t => y2 t - Y2 t with hη2
  have lY1 : LipI L Y1 := LipI.of_contDiff (contDiff_YK1 h P P2 x0)
  have lY2 : LipI L Y2 := LipI.of_contDiff (contDiff_YK2 h P P2)
  have l1 : LipI L η1 := h1.sub lY1
  have l2 : LipI L η2 := h2.sub lY2
  set H : ℝ → ℝ := fun t => (3 / 2) * (Y1 t * η2 t - Y2 t * η1 t) -
    (η1 t * pK1 θ ε P P2 t + η2 t * pK2 θ ε P P2 t) with hH
  set Z : ℝ → ℝ := fun t => (3 / 2) * (η1 t * v2 t + Y1 t * deriv η2 t - η2 t * v1 t -
    Y2 t * deriv η1 t) - (fK θ ε P P2 t * (deriv η1 t * sin (θ + t) - deriv η2 t * cos (θ + t)) -
      gK θ ε P P2 t * (deriv η1 t * sin t - deriv η2 t * cos t)) with hZ
  have hd : ∀ᵐ t, t ∈ Ioo 0 L → DifferentiableAt ℝ y1 t ∧ DifferentiableAt ℝ y2 t := by
    filter_upwards [h1.ae_diff hL, h2.ae_diff hL] with t d1 d2 ht using ⟨d1 ht, d2 ht⟩
  have dη1 : ∀ t, DifferentiableAt ℝ y1 t → HasDerivAt η1 (deriv y1 t - v1 t) t := fun t d =>
    d.hasDerivAt.sub (hasDerivAt_YK1 h P P2 x0 t)
  have dη2 : ∀ t, DifferentiableAt ℝ y2 t → HasDerivAt η2 (deriv y2 t - v2 t) t := fun t d =>
    d.hasDerivAt.sub (hasDerivAt_YK2 h P P2 t)
  have hZ0 : ∫ t in (0 : ℝ)..L, Z t = 0 := by
    have hHd : ∀ᵐ t, t ∈ Ioo 0 L → HasDerivAt H (Z t) t := by
      filter_upwards [hd] with t ht ht'
      obtain ⟨d1, d2⟩ := ht ht'
      have k1 := dη1 t d1
      have k2 := dη2 t d2
      have hh := (((hasDerivAt_YK1 (ε := ε) h P P2 x0 t).mul k2).sub
        ((hasDerivAt_YK2 (ε := ε) h P P2 t).mul k1)).const_mul (3 / 2) |>.sub
        ((k1.mul (hasDerivAt_pK1 (ε := ε) h P P2 t)).add (k2.mul (hasDerivAt_pK2 (ε := ε) h P P2 t)))
      refine hh.congr_deriv ?_
      simp only [hZ, k1.deriv, k2.deriv, pK1, pK2]
      ring
    have lH : LipI L H :=
      (((lY1.mul l2).sub (lY2.mul l1)).const_mul _).sub
        ((l1.mul (LipI.of_contDiff (contDiff_pK1 h P P2))).add
          (l2.mul (LipI.of_contDiff (contDiff_pK2 h P P2))))
    rw [ftc hL lH hHd]
    have e10 : η1 0 = 0 := z10
    have e20 : η2 0 = 0 := z20
    have e1L : η1 L = 0 := z1L
    have e2L : η2 L = 0 := z2L
    simp only [hH, e10, e20, e1L, e2L]
    ring
  have hpt : ∀ᵐ t, t ∈ Ioo 0 L → Fint θ y1 y2 t =
      Fint θ η1 η2 t + Fint θ Y1 Y2 t + Z t := by
    filter_upwards [hd] with t ht ht'
    obtain ⟨d1, d2⟩ := ht ht'
    have k1 := (dη1 t d1).deriv
    have k2 := (dη2 t d2).deriv
    have a1 := e1_vK (ε := ε) h P P2 t
    have a2 := e2_vK (ε := ε) h P P2 t
    simp only [Fint, hZ, k1, k2, hY1, hY2, deriv_YK1 h, deriv_YK2 h, ← hv1, ← hv2] at a1 a2 ⊢
    simp only [hη1, hη2]
    linear_combination (-(((deriv y1 t - v1 t) * sin (θ + t) -
      (deriv y2 t - v2 t) * cos (θ + t)))) * a1 +
      (-(((deriv y1 t - v1 t) * sin t - (deriv y2 t - v2 t) * cos t))) * a2
  have cfe := continuous_fK (ε := ε) h P P2
  have cge := continuous_gK (ε := ε) h P P2
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM L f := fun f hf => BM.of_continuous hf
  have bv1 : BM L v1 := bc _ (continuous_vK1 h P P2)
  have bv2 : BM L v2 := bc _ (continuous_vK2 h P P2)
  have bZ : BM L Z :=
    (((((BM.of_lip l1).mul bv2).add ((BM.of_lip lY1).mul (BM.deriv l2))).sub
      ((BM.of_lip l2).mul bv1)).sub ((BM.of_lip lY2).mul (BM.deriv l1))).const_mul _ |>.sub
      (((bc _ cfe).mul (((BM.deriv l1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv l2).mul (bc _ (by fun_prop))))).sub
        ((bc _ cge).mul (((BM.deriv l1).mul (bc _ (by fun_prop))).sub
          ((BM.deriv l2).mul (bc _ (by fun_prop))))))
  have iη := (bm_FintL (θ := θ) l1 l2).ii hL
  have iY := (bm_FintL (θ := θ) lY1 lY2).ii hL
  have iZ := bZ.ii hL
  rw [integral_congr_ioo hL hpt, intervalIntegral.integral_add (iη.add iY) iZ,
    intervalIntegral.integral_add iη iY, hZ0, add_zero]

/-- **Extension by zero**: if `η` vanishes at `ϰ`, then `t ↦ η(min t ϰ)` vanishes on `[ϰ, γ]`
and local integrals over `[0, γ]` of the extension equal those of `η` over `[0, ϰ]`. -/
theorem integral_extend {κ γ : ℝ} (hκ0 : 0 ≤ κ) (hκγ : κ ≤ γ) {η1 η2 : ℝ → ℝ}
    (z1 : η1 κ = 0) (z2 : η2 κ = 0) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hΦ : ∀ t, Φ t 0 0 0 0 = 0)
    (hi : IntervalIntegrable (fun t => Φ t (η1 (min t κ)) (η2 (min t κ))
      (deriv (fun s => η1 (min s κ)) t) (deriv (fun s => η2 (min s κ)) t)) volume 0 γ) :
    ∫ t in (0 : ℝ)..γ, Φ t (η1 (min t κ)) (η2 (min t κ))
        (deriv (fun s => η1 (min s κ)) t) (deriv (fun s => η2 (min s κ)) t) =
      ∫ t in (0 : ℝ)..κ, Φ t (η1 t) (η2 t) (deriv η1 t) (deriv η2 t) := by
  have hi1 := hi.mono_set (uIcc_subset_uIcc (left_mem_uIcc) (by
    rw [uIcc_of_le (hκ0.trans hκγ)]; exact ⟨hκ0, hκγ⟩))
  have hi2 := hi.mono_set (uIcc_subset_uIcc (by
    rw [uIcc_of_le (hκ0.trans hκγ)]; exact ⟨hκ0, hκγ⟩) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hA : ∫ t in (0 : ℝ)..κ, Φ t (η1 (min t κ)) (η2 (min t κ))
        (deriv (fun s => η1 (min s κ)) t) (deriv (fun s => η2 (min s κ)) t) =
      ∫ t in (0 : ℝ)..κ, Φ t (η1 t) (η2 t) (deriv η1 t) (deriv η2 t) := by
    refine integral_congr_ioo hκ0 (ae_of_all _ fun t ht => ?_)
    have ev : ∀ f : ℝ → ℝ, (fun s => f (min s κ)) =ᶠ[𝓝 t] f := fun f =>
      Filter.eventually_of_mem (Iio_mem_nhds ht.2) fun x hx => by show f (min x κ) = f x; rw [min_eq_left (le_of_lt (show x < κ from hx))]
    rw [(ev η1).deriv_eq, (ev η2).deriv_eq, min_eq_left ht.2.le]
  have hB : ∫ t in κ..γ, Φ t (η1 (min t κ)) (η2 (min t κ))
        (deriv (fun s => η1 (min s κ)) t) (deriv (fun s => η2 (min s κ)) t) = 0 := by
    rw [← intervalIntegral.integral_zero (a := κ) (b := γ) (μ := volume)]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hκγ] at ht
    have ev : ∀ f : ℝ → ℝ, f κ = 0 → (fun s => f (min s κ)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      fun f hf => Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun x hx => by
        simp [min_eq_right (le_of_lt (show κ < x from hx)), hf]
    rw [(ev η1 z1).deriv_eq, (ev η2 z2).deriv_eq, min_eq_right ht.1.le, z1, z2, deriv_const]
    exact hΦ t
  rw [hA, hB, add_zero]

theorem lipI_extend {κ γ : ℝ} (hκ0 : 0 ≤ κ) {f : ℝ → ℝ} (hf : LipI κ f) :
    LipI γ fun t => f (min t κ) := by
  obtain ⟨K, hK⟩ := hf
  refine ⟨K * 1, hK.comp ((LipschitzWith.id.min_const κ).lipschitzOnWith) ?_⟩
  intro t ht
  exact ⟨le_min ht.1 hκ0, min_le_right _ _⟩

/-- **`Ψ_ϰ(η) ≤ 0`** for Lipschitz `η` vanishing at both ends of `[0, ϰ]` (proof of Theorem
17.7.3): extending `η` by zero to `[0, γ]` gives the closed-curve expression of Lemma 17.7.1. -/
theorem psiK_closed_nonpos (h0 : π / 2 < θ) (h1 : θ < π) (hε0 : 0 ≤ ε) (hε1 : ε < π - θ)
    {η1 η2 : ℝ → ℝ} (l1 : LipI (π - θ - ε) η1) (l2 : LipI (π - θ - ε) η2)
    (a1 : η1 0 = 0) (a2 : η2 0 = 0) (b1 : η1 (π - θ - ε) = 0) (b2 : η2 (π - θ - ε) = 0) :
    PsiK θ ε η1 η2 ≤ 0 := by
  have hpi := pi_pos
  set κ := π - θ - ε with hκ
  have hκ0 : 0 ≤ κ := by linarith
  have hκγ : κ ≤ π - θ := by linarith
  have hγ0 : 0 < π - θ := by linarith
  have hγ1 : π - θ < π / 2 := by linarith
  set e1 : ℝ → ℝ := fun t => η1 (min t κ) with he1
  set e2 : ℝ → ℝ := fun t => η2 (min t κ) with he2
  have m1 : LipI (π - θ) e1 := lipI_extend hκ0 l1
  have m2 : LipI (π - θ) e2 := lipI_extend hκ0 l2
  have c10 : e1 0 = 0 := by simp [he1, min_eq_left hκ0, a1]
  have c20 : e2 0 = 0 := by simp [he2, min_eq_left hκ0, a2]
  have c1γ : e1 (π - θ) = 0 := by simp only [he1]; rw [min_eq_right hκγ, b1]
  have c2γ : e2 (π - θ) = 0 := by simp only [he2]; rw [min_eq_right hκγ, b2]
  have hcc := (closed_curves hγ0 hγ1 m1 m2 c10 c20 c1γ c2γ).1
  have hrw : ∀ t, (deriv e1 t * sin (π - θ - t) + deriv e2 t * cos (π - θ - t)) ^ 2 =
      (deriv e1 t * sin (θ + t) - deriv e2 t * cos (θ + t)) ^ 2 := fun t => by
    rw [show π - θ - t = π - (θ + t) by ring, sin_pi_sub, cos_pi_sub]; ring
  simp only [hrw] at hcc
  have bc : ∀ f : ℝ → ℝ, Continuous f → BM (π - θ) f := fun f hf => BM.of_continuous hf
  have iA : IntervalIntegrable (fun t => e1 t * deriv e2 t - e2 t * deriv e1 t) volume 0 (π - θ) :=
    (((BM.of_lip m1).mul (BM.deriv m2)).sub ((BM.of_lip m2).mul (BM.deriv m1))).ii hγ0.le
  have iB : IntervalIntegrable (fun t => (deriv e1 t * sin (θ + t) - deriv e2 t * cos (θ + t)) ^ 2 +
      (deriv e1 t * sin t - deriv e2 t * cos t) ^ 2) volume 0 (π - θ) :=
    (((((BM.deriv m1).mul (bc _ (by fun_prop))).sub ((BM.deriv m2).mul
      (bc _ (by fun_prop)))).pow 2).add ((((BM.deriv m1).mul (bc _ (by fun_prop))).sub
        ((BM.deriv m2).mul (bc _ (by fun_prop)))).pow 2)).ii hγ0.le
  have eA := integral_extend hκ0 hκγ b1 b2 (fun _ a b da db => a * db - b * da)
    (fun _ => by ring) iA
  have eB := integral_extend hκ0 hκγ b1 b2
    (fun t _ _ da db => (da * sin (θ + t) - db * cos (θ + t)) ^ 2 + (da * sin t - db * cos t) ^ 2)
    (fun _ => by ring) iB
  rw [eA, eB] at hcc
  rw [PsiK, a1, b1, b2]
  simpa [tipCost] using hcc

end PartialQ

end AngledSofa.Obtuse
