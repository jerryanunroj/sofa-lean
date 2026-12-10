import SofaProof.ThreeSofa.Slices
import SofaProof.OnePhase.Area

/-!
# The area of the three-phase sofa by horizontal slices (the area (13.4))

From the slice description `mem_iff_of_swept`, Cavalieri's principle gives
`|G_θ| = 2 ∫₀¹ (x₀ - c_β₁(σ(y))) dy - 2 ∫₀^H (x₀ - Ln(y)) dy`.  The substitutions `y = c_β₂(u)`,
`y = E_D₂(u)` and `y = q₂(u)` (`OnePhase.integral_image_invFunOn`) turn these into the
integrals of `slice_identity`, which equal `∫₀^ψ ρ_β (1 + cos)`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set MeasureTheory

set_option linter.unusedSectionVars false

theorem volume_Icc_diff_Ioo {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    volume (Icc a b \ Ioo c d) = ENNReal.ofReal ((b - a) - (d - c)) := by
  rw [measure_diff (Ioo_subset_Icc_self.trans (Icc_subset_Icc hac hdb)) measurableSet_Ioo.nullMeasurableSet
    measure_Ioo_lt_top.ne, Real.volume_Icc, Real.volume_Ioo, ← ENNReal.ofReal_sub (b - a) (by linarith : (0 : ℝ) ≤ d - c)]

/-- The length of the slice of `G_θ` at height `y ∈ [0, 1]`. -/
def len (θ t₁ y : ℝ) : ℝ :=
  2 * (x0 θ t₁ - Lc θ t₁ y) - 2 * (Ico 0 (Hn θ t₁)).indicator (fun y => x0 θ t₁ - Ln θ t₁ y) y

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

theorem setIntegral_Icc_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Icc a b, f u = ∫ u in a..b, f u := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

variable (h1 : 0 < G1 θ t₁) (h1' : G1 θ t₁ ≤ 1) (h2 : T2 θ t₁)
include h1 h1' h2

theorem integral_Lc : IntegrableOn (fun y => x0 θ t₁ - Lc θ t₁ y) (Icc 0 1) ∧
    ∫ y in Icc 0 1, (x0 θ t₁ - Lc θ t₁ y) =
      ∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * sin u * (x0 θ t₁ - cx θ t₁ u) := by
  have h := OnePhase.integral_image_invFunOn (f := cy θ t₁) (g := fun u => x0 θ t₁ - cx θ t₁ u)
    (a := 0) (b := θ - t₁) H.hasDerivAt_cy (H.cy_strictAnti h1 h1' h2).injOn
    (by have := H.continuous_cx; fun_prop) (by have := H.continuous_rho; fun_prop)
  rw [H.image_cy h1 h1' h2] at h
  refine ⟨h.1, ?_⟩
  rw [show (fun y => x0 θ t₁ - Lc θ t₁ y) =
    (fun y => x0 θ t₁ - cx θ t₁ (Function.invFunOn (cy θ t₁) (Icc 0 (θ - t₁)) y)) from rfl, h.2,
    ← H.setIntegral_Icc_eq H.psi_pos.le]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have := H.rho_ge_half h1 h1' h2 hu.2
  have := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans H.psi_lt_pi.le)
  rw [abs_neg, abs_of_nonneg (by positivity)]

theorem integral_tail :
    IntegrableOn (fun y => x0 θ t₁ - ex θ t₁ (Function.invFunOn (ey θ t₁) (Icc 0 (θ - t₁)) y))
      (Icc 0 (qy θ t₁ (θ - t₁))) ∧
    ∫ y in Icc 0 (qy θ t₁ (θ - t₁)),
        (x0 θ t₁ - ex θ t₁ (Function.invFunOn (ey θ t₁) (Icc 0 (θ - t₁)) y)) =
      ∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * sin u * (x0 θ t₁ - ex θ t₁ u) := by
  have h := OnePhase.integral_image_invFunOn (f := ey θ t₁) (g := fun u => x0 θ t₁ - ex θ t₁ u)
    (a := 0) (b := θ - t₁) H.hasDerivAt_ey (H.ey_strictMono h1 h1' h2).injOn
    (by have := H.continuous_ex; fun_prop) (by have := H.continuous_rho; fun_prop)
  rw [H.image_ey h1 h1' h2] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, ← H.setIntegral_Icc_eq H.psi_pos.le]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have := H.rho_le_one h1 h1' h2 hu.2
  have := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans H.psi_lt_pi.le)
  have : 0 ≤ 1 - rho θ t₁ u := by linarith
  rw [abs_of_nonneg (by positivity)]

theorem integral_core :
    IntegrableOn (fun y => x0 θ t₁ - qx θ t₁ (Function.invFunOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)) y))
      (Icc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) ∧
    ∫ y in Icc (qy θ t₁ (θ - t₁)) (Hn θ t₁),
        (x0 θ t₁ - qx θ t₁ (Function.invFunOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)) y)) =
      ∫ u in (θ / 2)..(θ - t₁),
        -(GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u) * (x0 θ t₁ - qx θ t₁ u) := by
  have h := OnePhase.integral_image_invFunOn (f := qy θ t₁) (g := fun u => x0 θ t₁ - qx θ t₁ u)
    (a := θ / 2) (b := θ - t₁) H.hasDerivAt_qy (H.qy_strictAnti h1).injOn
    (by have := H.continuous_qx; fun_prop)
    (by have := H.continuous_FF; have := H.continuous_GG; fun_prop)
  rw [H.image_qy h1 h1' h2] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, ← H.setIntegral_Icc_eq (by linarith [H.t1_lt])]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hF := (H.FF_core h1 h1' h2 (t := u) (by linarith [hu.1, H.t1_lt]) hu.2).1
  have hG := (H.GG_core h1 h1' h2 (t := u) (by linarith [hu.1, H.t1_lt]) hu.2).1
  have hGF := H.GG_le_FF h1 hu.1 hu.2
  have hs1 : 0 ≤ sin (θ - u) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.2, H.t1_pos])
    (by linarith [hu.1, H.lt, H.θ_pos])
  have hss : sin (θ - u) ≤ sin u := by
    have e := sin_sub_sin u (θ - u)
    have : 0 ≤ sin ((u - (θ - u)) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1])
      (by linarith [hu.2, H.lt, H.t1_pos, H.θ_pos, pi_pos])
    have : 0 < cos ((u + (θ - u)) / 2) := cos_pos_of_mem_Ioo
      ⟨by linarith [H.θ_pos, pi_pos], by linarith [H.lt]⟩
    nlinarith
  have : GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u ≤ 0 := by nlinarith
  rw [abs_of_nonpos this]

variable (hW : 1 - sin (θ - t₁) ≤ sin t₁ / 2) (hN : SweptNiche θ t₁)
include hW hN

theorem slice_volume (y : ℝ) :
    volume {x : ℝ | !₂[x, y] ∈ threePhaseSofa θ t₁} =
      (Icc 0 1).indicator (fun y => ENNReal.ofReal (len θ t₁ y)) y := by
  by_cases hy : y ∈ Icc 0 1
  · rw [indicator_of_mem hy]
    have hL := H.Lc_le_cx0 h1 h1' h2 hW hy
    have hx := H.cx0_le_x0 h1 h1' h2
    by_cases hH : y < Hn θ t₁
    · have hyH : y ∈ Icc 0 (Hn θ t₁) := ⟨hy.1, hH.le⟩
      have hLn := H.cx0_le_Ln h1 h1' h2 hW hyH
      have hLx := H.Ln_le_x0 h1 h1' h2 hyH
      have e : {x : ℝ | !₂[x, y] ∈ threePhaseSofa θ t₁} =
          Icc (Lc θ t₁ y) (2 * x0 θ t₁ - Lc θ t₁ y) \ Ioo (Ln θ t₁ y) (2 * x0 θ t₁ - Ln θ t₁ y) := by
        ext x
        simp only [mem_setOf_eq, H.mem_iff_of_swept h1 h1' h2 hN, mem_diff, mem_Icc, mem_Ioo]
        have := hy.1; have := hy.2
        tauto
      rw [e, volume_Icc_diff_Ioo (by linarith) (by linarith) (by linarith), len,
        indicator_of_mem (show y ∈ Ico 0 (Hn θ t₁) from ⟨hy.1, hH⟩)]
      congr 1; ring
    · have e : {x : ℝ | !₂[x, y] ∈ threePhaseSofa θ t₁} =
          Icc (Lc θ t₁ y) (2 * x0 θ t₁ - Lc θ t₁ y) := by
        ext x
        simp only [mem_setOf_eq, H.mem_iff_of_swept h1 h1' h2 hN, mem_Icc]
        have := hy.1; have := hy.2
        tauto
      rw [e, Real.volume_Icc, len, indicator_of_notMem (show y ∉ Ico 0 (Hn θ t₁) from fun h => hH h.2)]
      congr 1; ring
  · rw [indicator_of_notMem hy]
    have : {x : ℝ | !₂[x, y] ∈ threePhaseSofa θ t₁} = ∅ := by
      ext x
      simp only [mem_setOf_eq, H.mem_iff_of_swept h1 h1' h2 hN, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, h1⟩, -⟩
      exact hy ⟨h0, h1⟩
    rw [this, measure_empty]

/-- **The area (13.4) of the three-phase sofa**, from the swept niche. -/
theorem volume_eq :
    volume (threePhaseSofa θ t₁) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..(θ - t₁), rho θ t₁ u * (1 + cos u)) := by
  have hHn := H.Hn_le_one h1 h1' h2
  have hq0 := (H.qy_psi_pos h1).le
  have hqH := H.qy_psi_le_Hn h1 h1' h2
  obtain ⟨hLi, hLv⟩ := H.integral_Lc h1 h1' h2
  obtain ⟨hTi, hTv⟩ := H.integral_tail h1 h1' h2
  obtain ⟨hCi, hCv⟩ := H.integral_core h1 h1' h2
  set g := fun y => x0 θ t₁ - Ln θ t₁ y with hg
  have hgT : EqOn (fun y => x0 θ t₁ - ex θ t₁ (Function.invFunOn (ey θ t₁) (Icc 0 (θ - t₁)) y)) g
      (Icc 0 (qy θ t₁ (θ - t₁))) := fun y hy => by simp only [hg, Ln, if_pos hy.2]
  have hgC : EqOn (fun y => x0 θ t₁ - qx θ t₁ (Function.invFunOn (qy θ t₁) (Icc (θ / 2) (θ - t₁)) y))
      g (Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) := fun y hy => by
    simp only [hg, Ln, if_neg (not_le.2 hy.1)]
  have hgTi : IntegrableOn g (Icc 0 (qy θ t₁ (θ - t₁))) := hTi.congr_fun hgT measurableSet_Icc
  have hgCi : IntegrableOn g (Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) :=
    (hCi.mono_set Ioc_subset_Icc_self).congr_fun hgC measurableSet_Ioc
  have hdisj : Disjoint (Icc 0 (qy θ t₁ (θ - t₁))) (Ioc (qy θ t₁ (θ - t₁)) (Hn θ t₁)) :=
    Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1.2 h2.1
  have hunion := Icc_union_Ioc_eq_Icc hq0 hqH
  have hgi : IntegrableOn g (Icc 0 (Hn θ t₁)) := by rw [← hunion]; exact hgTi.union hgCi
  have hgv : ∫ y in Icc 0 (Hn θ t₁), g y =
      (∫ u in (0 : ℝ)..(θ - t₁), (1 - rho θ t₁ u) * sin u * (x0 θ t₁ - ex θ t₁ u)) +
      ∫ u in (θ / 2)..(θ - t₁),
        -(GG θ t₁ u * sin (θ - u) - FF θ t₁ u * sin u) * (x0 θ t₁ - qx θ t₁ u) := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hgTi hgCi,
      setIntegral_congr_fun measurableSet_Icc hgT.symm,
      setIntegral_congr_fun measurableSet_Ioc hgC.symm, ← integral_Icc_eq_integral_Ioc]
    rw [hTv, hCv]
  have hind : IntegrableOn ((Ico 0 (Hn θ t₁)).indicator g) (Icc 0 1) :=
    ((integrable_indicator_iff measurableSet_Ico).2 (hgi.mono_set Ico_subset_Icc_self)).integrableOn
  have hlen : IntegrableOn (len θ t₁) (Icc 0 1) := (hLi.const_mul 2).sub (hind.const_mul 2)
  have hnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ len θ t₁ y := fun y hy => by
    have hL := H.Lc_le_cx0 h1 h1' h2 hW hy
    have hx := H.cx0_le_x0 h1 h1' h2 hW
    rw [len]
    by_cases hH : y < Hn θ t₁
    · rw [indicator_of_mem (show y ∈ Ico 0 (Hn θ t₁) from ⟨hy.1, hH⟩)]
      have := H.cx0_le_Ln h1 h1' h2 hW ⟨hy.1, hH.le⟩
      linarith
    · rw [indicator_of_notMem (show y ∉ Ico 0 (Hn θ t₁) from fun h => hH h.2)]
      linarith
  have hmeas : MeasurableSet (threePhaseSofa θ t₁) :=
    (isClosed_sofaOfArm θ (threePhaseArm θ t₁)).measurableSet
  rw [OnePhase.volume_eq_lintegral_horiz hmeas]
  simp_rw [H.slice_volume h1 h1' h2 hW hN]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hlen
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn))]
  congr 1
  rw [← H.slice_identity]
  have e1 : ∫ y in Icc (0 : ℝ) 1, len θ t₁ y =
      2 * (∫ y in Icc (0 : ℝ) 1, (x0 θ t₁ - Lc θ t₁ y)) -
        2 * ∫ y in Icc (0 : ℝ) 1, (Ico 0 (Hn θ t₁)).indicator g y := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hLi.const_mul 2) (hind.const_mul 2)]
    rfl
  rw [e1, setIntegral_indicator measurableSet_Ico,
    inter_eq_right.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hHn)),
    ← integral_Icc_eq_integral_Ico, hgv, hLv]
  ring

end Hyp

end AngledSofa.ThreeSofa
