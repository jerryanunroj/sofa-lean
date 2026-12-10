import SofaProof.Paper.Ch18AttainContact
import SofaProof.Obtuse.PartialII.EndRadius
import SofaProof.Obtuse.PartialII.PsiKMode

/-!
# Corollary 18.7.1, part 2: the stationary radii are positive

For `π/2 < θ < π` and `0 < ε < γ` (proof of Corollary 18.7.1):

* `mII_pos`: the amplitude `m > 0` (`cos γ̄ > 0` and `χ N₂ > 0`, Lemma 17.7.2);
* `phiII_ge`: on `[−X_ϰ, X_ϰ]` the minimum of `cos x + χ sin x` occurs at `−X_ϰ`
  (here `X_ϰ ≤ π/2` by Lemma 14.2.2, `XkII_mem`);
* `rhoAK_ge`, `rhoA0_pos`, `rhoAK_pos`, `rhoCK_pos`: hence `ϱ_A(t) ≥ ϱ_A(0) > 0` by Lemma 18.6.2
  (`s ϱ_A(0) > tan(ε/2)`), and `ϱ_C(t) = ϱ_A(ϰ − t) > 0`;
* `ell_pos`: `ℓ_ε > 0`;
* `rhoA_add_rhoC_ge`: the sum of the radii is `2r₀ + 2m cos ν(t − ϰ/2) ≥ 2/(2 + c)`.
-/

noncomputable section

namespace AngledSofa.Obtuse.Attain

open Real Set PartialQ

variable {θ ε : ℝ}

set_option linter.unusedSectionVars false

namespace Std

variable (h : Std θ ε)
include h

theorem mII_pos : 0 < mII θ ε := by
  have hg := cos_gbar_pos h.h0 h.hε0 h.hε1
  have hN := chiN2II_pos h.h0 h.h1 h.hε0.le h.hε1
  have h2 := Teardrop.two_add_cos_pos θ
  have hs := h.sin_pos
  unfold mII
  positivity

theorem XkII_le : XkII θ ε ≤ π / 2 := (XkII_mem h.h0 h.h1 h.hε0.le h.hε1).2

theorem XkII_pos : 0 < XkII θ ε := (XkII_mem h.h0 h.h1 h.hε0.le h.hε1).1

/-- `|ν (t − ϰ/2)| ≤ X_ϰ` on `[0, ϰ]`. -/
theorem phase_abs_le {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    |Teardrop.ν θ * (t - (π - θ - ε) / 2)| ≤ XkII θ ε := by
  have hν := h.angle.ν_pos
  rw [abs_le, XkII]
  unfold kap at ht
  constructor <;> nlinarith [ht.1, ht.2]

/-- The minimum of `φ(x) = cos νx + χ sin νx` on `[−ϰ/2, ϰ/2]` is `Φ₋ = φ(−ϰ/2)`. -/
theorem phiII_ge {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    PhiMinusII θ ε ≤ phiII θ (t - (π - θ - ε) / 2) := by
  have ha := h.phase_abs_le ht
  set a := Teardrop.ν θ * (t - (π - θ - ε) / 2)
  have hX := h.XkII_le
  have hpi := pi_pos
  have hcos : cos (XkII θ ε) ≤ cos a := by
    rw [← cos_abs a]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (by linarith) ha
  have hsin : sin (-XkII θ ε) ≤ sin a :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [le_abs_self a])
      (by linarith [neg_abs_le a])
  rw [sin_neg] at hsin
  have hχ := h.angle.χ_pos
  unfold phiII PhiMinusII
  nlinarith [mul_le_mul_of_nonneg_left hsin hχ.le]

theorem rhoAK_ge {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : rhoAK θ ε 0 ≤ rhoAK θ ε t := by
  rw [rhoAK_zero, rhoA0II, rhoAK]
  have := mul_le_mul_of_nonneg_left (h.phiII_ge ht) h.mII_pos.le
  linarith

/-- Lemma 18.6.2: `tan(ε/2) < s ϱ_A(0)`. -/
theorem endRadius : tan (ε / 2) < sin θ * rhoAK θ ε 0 := by
  rw [rhoAK_zero]; exact lem1862 θ h.h0 h.h1 ε ⟨h.hε0.le, h.hε1⟩

theorem tan_half_pos : 0 < tan (ε / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [h.hε0]) (by linarith [h.hε1, h.h0, pi_pos])

theorem rhoA0_pos : 0 < rhoAK θ ε 0 := by
  have := h.endRadius
  have := h.tan_half_pos
  have hs := h.sin_pos
  by_contra hc; push Not at hc
  nlinarith

theorem rhoAK_pos {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : 0 < rhoAK θ ε t :=
  h.rhoA0_pos.trans_le (h.rhoAK_ge ht)

theorem rhoCK_pos {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) : 0 < rhoCK θ ε t := by
  rw [rhoCK]
  unfold kap at ht
  exact h.rhoAK_pos ⟨by linarith [ht.2], by unfold kap; linarith [ht.1]⟩

theorem ell_pos : 0 < ellII θ ε := by
  have := h.sin_rhoA0
  have := h.endRadius
  have := h.tan_half_pos
  linarith

/-- `ϱ_A + ϱ_C = 2r₀ + 2m cos ν(t − ϰ/2) ≥ 2/(2 + c)`. -/
theorem rhoA_add_rhoC_ge {t : ℝ} (ht : t ∈ Icc 0 (kap θ ε)) :
    2 / (2 + cos θ) ≤ rhoAK θ ε t + rhoCK θ ε t := by
  have ha := h.phase_abs_le ht
  have hX := h.XkII_le
  have hc : 0 ≤ cos (Teardrop.ν θ * (t - (π - θ - ε) / 2)) := by
    rw [← cos_abs]
    exact cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (Teardrop.ν θ * (t - (π - θ - ε) / 2)),
      pi_pos], by linarith⟩
  rw [rhoCK_eq, rhoAK, phiII]
  have := mul_nonneg h.mII_pos.le hc
  have e : 2 / (2 + cos θ) = 1 / (2 + cos θ) + 1 / (2 + cos θ) := by ring
  rw [e]
  nlinarith

end Std

end AngledSofa.Obtuse.Attain
