import SofaProof.Paper.Ch16L1622Deriv
import SofaProof.Paper.Ch16L1622Phase
import SofaProof.FiveSofa.MomentsBridge

/-!
# Lemma 16.2.2: variation with the cut

**Lemma 16.2.2.** At fixed `θ` and `L`, `d + 2Φ` increases with strictly positive derivative. At
`d = L` the derivatives `u_d`, `v_d`, `Φ_d` vanish.

The setting is Section 16.2: `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max = θ₂/2` and `0 ≤ d ≤ L`. The moment
solution `u = uSol`, `v = vSol` is the one of `Ch16L1622Sol.lean`, and its uniqueness is
`Prm.unique`. `Φ` is any function with values in `[0, π/2)` that solves the phase equation
(16.4) for every `d ∈ [0, L]`. Such a `Φ` exists and is unique (`Prm.phase_existsUnique`).

The proof follows the paper:

* `Prm.p_le`, `Prm.Bph_ge`: `p ≤ (v - 1) sin L`, since `Y` decreases. Hence `B ≥ 2s`, and
  `sλ ≥ B` gives `λ ≥ 2`.
* `Prm.core`: differentiating (16.4) at fixed angle gives `λ Φ_d = sin(θ - Φ) u_d - sin Φ v_d`.
  The two terms oppose each other (`Prm.uD_mul_vD_nonneg`), so `λ |Φ_d| ≤ J < 1 ≤ λ/2` by
  (16.14) (`Prm.bounds_1614`) and `0 < X(d) < 2`.
* `lemma_16_2_2`: the statement in `θ`. `phi_deriv_1622` is the formula for `Φ_d`.

All derivatives in `d` are taken within `[0, L]`, so they are one-sided at the ends.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AngledSofa.Paper.L1622

open Real Set intervalIntegral AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621 AngledSofa.FiveSofa.Moments

/-- `A = 1/2 + a + p/r` of (16.4), with `p = s u`. -/
def Aph (a s L d : ℝ) : ℝ := 1 / 2 + a + s * (s * uSol a s L d)

/-- `B = (1 + v)/r - a p` of (16.4). -/
def Bph (a s L d : ℝ) : ℝ := s * (1 + vSol a s L d) - a * (s * uSol a s L d)

theorem hasDerivAt_Aph {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    HasDerivAt (Aph a s L) (s * (s * uD a s L d)) d :=
  (((hasDerivAt_uSol hs hM).const_mul s).const_mul s).const_add _

theorem hasDerivAt_Bph {a s L d : ℝ} (hs : s ≠ 0) (hM : Mden a s L d ≠ 0) :
    HasDerivAt (Bph a s L) (s * vD a s L d - a * (s * uD a s L d)) d :=
  ((((hasDerivAt_vSol hs hM).const_add 1).const_mul s).sub
    (((hasDerivAt_uSol hs hM).const_mul s).const_mul a)).congr_deriv (by ring)

namespace Prm

variable {a s L : ℝ} (h : Prm a s L)
include h

theorem Aph_gt {d : ℝ} (hd : d ∈ Icc 0 L) : 1 / 2 < Aph a s L d := by
  have := h.uSol_pos hd; have := h.s_pos; have := h.a_nonneg
  unfold Aph; nlinarith [mul_pos (mul_pos h.s_pos h.s_pos) (h.uSol_pos hd)]

/-- **`p ≤ (v - 1) sin L`** (Section 16.1.3, recovery of the angle): `Y` decreases, so the cosine
moment is at most `∫₀^L (v - 1) cos x dx`. -/
theorem p_le {d : ℝ} (hd : d ∈ Icc 0 L) :
    s * uSol a s L d ≤ (vSol a s L d - 1) * sin L := by
  have hM := h.setup hd
  have hY := hM.Y_anti
  have hc := hM.cont_pw
  have h0 : pw d (Y1 a s L d) (Y2 a s L d) 0 = vSol a s L d := by
    rw [MomentSetup.pw_of_le hd.1, Y1_zero]
  rw [← hM.cosine]
  have := integral_mono_on (μ := MeasureTheory.volume) h.L_pos.le
    ((by fun_prop : Continuous fun x => (pw d (Y1 a s L d) (Y2 a s L d) x - 1) * cos x).intervalIntegrable 0 L)
    ((by fun_prop : Continuous fun x => (vSol a s L d - 1) * cos x).intervalIntegrable 0 L)
    fun x hx => by
      have hle : pw d (Y1 a s L d) (Y2 a s L d) x ≤ pw d (Y1 a s L d) (Y2 a s L d) 0 :=
        hY.antitoneOn ⟨le_rfl, h.L_pos.le⟩ hx hx.1
      have hcos : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos],
        hx.2.trans h.L_le_half_pi⟩
      rw [h0] at hle
      exact mul_le_mul_of_nonneg_right (by linarith) hcos
  rw [integral_const_mul, integral_cos, sin_zero, sub_zero] at this
  exact this

/-- `v > 1` (Lemma 16.1.1). -/
theorem one_lt_v {d : ℝ} (hd : d ∈ Icc 0 L) : 1 < vSol a s L d := by
  have h1 := h.p_le hd
  have h2 := mul_pos h.s_pos (h.uSol_pos hd)
  have h3 := h.sinL_pos
  by_contra hv; push Not at hv
  nlinarith

/-- **`B ≥ 2s`** (Section 16.1.3): `B - 2s = s(v - 1) - a p ≥ 0`. -/
theorem Bph_ge {d : ℝ} (hd : d ∈ Icc 0 L) : 2 * s ≤ Bph a s L d := by
  have h1 := h.p_le hd
  have h2 := h.one_lt_v hd
  have h3 := h.sinL_pos
  have h4 : sin L ≤ 1 := sin_le_one L
  have ha := h.a_nonneg; have ha' := h.a_lt; have hs := h.s_ge
  have h5 : a * (s * uSol a s L d) ≤ a * ((vSol a s L d - 1) * sin L) :=
    mul_le_mul_of_nonneg_left h1 ha
  have h6 : (vSol a s L d - 1) * sin L ≤ vSol a s L d - 1 := by nlinarith
  unfold Bph
  nlinarith

/-- `0 < X(d) < 2` for the first arm at the cut. -/
theorem X_cut {d : ℝ} (hd : d ∈ Icc 0 L) : 0 < Xs a s L d d ∧ Xs a s L d d < 2 := by
  have hM := h.setup hd
  have hb := (hM.X_bounds hd.1).1
  have hu := hM.u_lt
  have hu0 := h.uSol_pos hd
  have hX := hM.X_le hd.1
  have hs := h.s_ge
  have hs0 := h.s_pos
  constructor
  · have : 0 < uSol a s L d + d / s := by have := hd.1; positivity
    have := exp_pos (-(a / s) * d)
    nlinarith
  · have : d / s ≤ 0.966 / 0.93 := by
      rw [div_le_div_iff₀ hs0 (by norm_num)]
      nlinarith [hd.2.trans h.L_le, hd.1]
    norm_num at this ⊢; linarith

/-- **The phase equations (16.4) have a unique solution** `Φ ∈ [0, π/2)` for `0 ≤ d ≤ L`. -/
theorem phase_existsUnique {d : ℝ} (hd : d ∈ Icc 0 L) :
    ∃! Φ, Φ ∈ Ico 0 (π / 2) ∧ Aph a s L d * cos Φ - Bph a s L d * sin Φ = 1 / 2 := by
  have hA := h.Aph_gt hd
  have hB : 0 < Bph a s L d := by linarith [h.Bph_ge hd, h.s_pos]
  obtain ⟨h1, h2⟩ := phiOf_spec hA.le hB
  refine ⟨phiOf (Aph a s L d) (Bph a s L d), ⟨h1, h2⟩, fun Φ hΦ => ?_⟩
  exact phase_unique (by linarith) hB ⟨hΦ.1.1, hΦ.1.2.le⟩ ⟨h1.1, h1.2.le⟩ hΦ.2 h2

theorem phi_eq {Φ : ℝ → ℝ}
    (hΦ : ∀ d ∈ Icc 0 L, Φ d ∈ Ico 0 (π / 2) ∧
      Aph a s L d * cos (Φ d) - Bph a s L d * sin (Φ d) = 1 / 2) :
    EqOn Φ (fun d => phiOf (Aph a s L d) (Bph a s L d)) (Icc 0 L) := by
  intro d hd
  have hA := h.Aph_gt hd
  have hB : 0 < Bph a s L d := by linarith [h.Bph_ge hd, h.s_pos]
  obtain ⟨h1, h2⟩ := phiOf_spec hA.le hB
  exact phase_unique (by linarith) hB ⟨(hΦ d hd).1.1, (hΦ d hd).1.2.le⟩ ⟨h1.1, h1.2.le⟩
    (hΦ d hd).2 h2

end Prm

/-- `|α x - β y| ≤ max |x| |y|` for `α, β ∈ [0, 1]` and `x, y` of the same weak sign. -/
theorem abs_comb_le {α β x y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hxy : 0 ≤ x * y) : |α * x - β * y| ≤ max |x| |y| := by
  set M := max |x| |y|
  have hx := abs_le.mp ((le_max_left |x| |y|).trans_eq rfl : |x| ≤ M)
  have hy := abs_le.mp ((le_max_right |x| |y|).trans_eq rfl : |y| ≤ M)
  rw [abs_le]
  rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
  · constructor <;> nlinarith [mul_nonneg hα0 hx0, mul_nonneg hβ0 hy0]
  · have : x * y = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hx0 hy0) hxy
    rcases mul_eq_zero.mp this with h0 | h0 <;> subst h0 <;>
      constructor <;> nlinarith [mul_nonneg hα0 hx0, mul_nonneg hβ0 (neg_nonneg.mpr hy0)]
  · have : x * y = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hx0 hy0) hxy
    rcases mul_eq_zero.mp this with h0 | h0 <;> subst h0 <;>
      constructor <;> nlinarith [mul_nonneg hα0 (neg_nonneg.mpr hx0), mul_nonneg hβ0 hy0]
  · constructor <;> nlinarith [mul_nonneg hα0 (neg_nonneg.mpr hx0), mul_nonneg hβ0 (neg_nonneg.mpr hy0)]

namespace Prm

variable {a s L : ℝ} (h : Prm a s L)
include h

/-- **The core of Lemma 16.2.2**, in the variables `a`, `s`. With `sλ = A sin Φ + B cos Φ`, the
phase angle has cut derivative `Φ_d` satisfying `λ Φ_d = sin(θ - Φ) u_d - sin Φ v_d`
(`sin(θ - Φ) = s cos Φ + a sin Φ`), and `λ ≥ 2`, `|Φ_d| < 1/2`. -/
theorem core {Φ : ℝ → ℝ}
    (hΦ : ∀ d ∈ Icc 0 L, Φ d ∈ Ico 0 (π / 2) ∧
      Aph a s L d * cos (Φ d) - Bph a s L d * sin (Φ d) = 1 / 2) {d : ℝ} (hd : d ∈ Icc 0 L) :
    ∃ Φ', HasDerivWithinAt Φ Φ' (Icc 0 L) d ∧
      (Aph a s L d * sin (Φ d) + Bph a s L d * cos (Φ d)) / s * Φ' =
        (s * cos (Φ d) + a * sin (Φ d)) * uD a s L d - sin (Φ d) * vD a s L d ∧
      2 ≤ (Aph a s L d * sin (Φ d) + Bph a s L d * cos (Φ d)) / s ∧ |Φ'| < 1 / 2 := by
  have hs := h.s_pos
  have hM := (h.Mden_pos hd).ne'
  have hA1 := h.Aph_gt hd
  have hB2 := h.Bph_ge hd
  have hB0 : 0 < Bph a s L d := by linarith
  set ψ : ℝ → ℝ := fun d => phiOf (Aph a s L d) (Bph a s L d) with hψdef
  have hAd := hasDerivAt_Aph (L := L) (d := d) (a := a) h.s_ne hM
  have hBd := hasDerivAt_Bph (L := L) (d := d) (a := a) h.s_ne hM
  have hdiff : DifferentiableAt ℝ ψ d :=
    differentiableAt_phiOf hAd.differentiableAt hBd.differentiableAt hA1.le hB0
  set Φ' := deriv ψ d with hΦ'
  have hψ : HasDerivAt ψ Φ' d := hdiff.hasDerivAt
  have hEq := h.phi_eq hΦ
  have hΦd : Φ d = ψ d := hEq hd
  refine ⟨Φ', hψ.hasDerivWithinAt.congr hEq hΦd, ?_⟩
  -- implicit differentiation of `A cos Φ - B sin Φ = 1/2` on `[0, L]`
  have hG := (hAd.mul ((hasDerivAt_cos (ψ d)).comp d hψ)).sub
    (hBd.mul ((hasDerivAt_sin (ψ d)).comp d hψ))
  have hG' : HasDerivWithinAt (fun d => Aph a s L d * cos (ψ d) - Bph a s L d * sin (ψ d)) 0
      (Icc 0 L) d := by
    refine (hasDerivWithinAt_const d (Icc 0 L) (1 / 2 : ℝ)).congr (fun y hy => ?_) ?_
    · rw [show ψ y = Φ y from (hEq hy).symm]; exact (hΦ y hy).2
    · rw [← hΦd]; exact (hΦ d hd).2
  have huniq := (uniqueDiffOn_Icc h.L_pos d hd).eq_deriv _ hG.hasDerivWithinAt hG'
  simp only [Function.comp_apply] at huniq
  rw [← hΦd] at huniq
  -- the multiplier `λ`
  set lam := (Aph a s L d * sin (Φ d) + Bph a s L d * cos (Φ d)) / s with hlam
  have hΦr := (hΦ d hd).1
  have hsin0 : 0 ≤ sin (Φ d) := sin_nonneg_of_nonneg_of_le_pi hΦr.1 (by linarith [pi_pos, hΦr.2])
  have hcos0 : 0 ≤ cos (Φ d) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hΦr.1], hΦr.2.le⟩
  have hlam_eq : lam * Φ' = (s * cos (Φ d) + a * sin (Φ d)) * uD a s L d - sin (Φ d) * vD a s L d := by
    rw [hlam, div_mul_eq_mul_div, div_eq_iff h.s_ne]
    linear_combination -huniq
  have hslam : Bph a s L d ≤ s * lam := by
    rw [hlam, mul_div_cancel₀ _ h.s_ne]
    have hid : (Aph a s L d * sin (Φ d) + Bph a s L d * cos (Φ d) - Bph a s L d) * sin (Φ d) =
        (1 - cos (Φ d)) * (Aph a s L d + 1 / 2) := by
      have := (hΦ d hd).2
      have := sin_sq_add_cos_sq (Φ d)
      linear_combination (-(cos (Φ d)) + 1) * (hΦ d hd).2 +
        Aph a s L d * this
    rcases eq_or_lt_of_le hsin0 with h0 | h0
    · have hΦ0 : Φ d = 0 := by
        have := sin_eq_zero_iff_of_lt_of_lt (x := Φ d) (by linarith [pi_pos, hΦr.1])
          (by linarith [pi_pos, hΦr.2])
        exact this.mp h0.symm
      rw [hΦ0, sin_zero, cos_zero]; linarith
    · have h1 : 0 ≤ (1 - cos (Φ d)) * (Aph a s L d + 1 / 2) :=
        mul_nonneg (by linarith [cos_le_one (Φ d)]) (by linarith)
      rw [← hid] at h1
      have := nonneg_of_mul_nonneg_left h1 h0
      linarith
  have hlam2 : 2 ≤ lam := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc hs
    linarith
  refine ⟨hlam_eq, hlam2, ?_⟩
  -- the bound `λ |Φ_d| ≤ J < 1`
  obtain ⟨b1, b2, b3⟩ := h.bounds_1614 hd
  have hX := h.X_cut hd
  have hσ : |1 - Xs a s L d d| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hJ1 : Jtv a s L d < 1 := by
    have := h.s_le
    have := abs_nonneg (1 - Xs a s L d d)
    nlinarith
  have hα0 : 0 ≤ s * cos (Φ d) + a * sin (Φ d) := by
    have := h.a_nonneg; positivity
  have hα1 : s * cos (Φ d) + a * sin (Φ d) ≤ 1 := by
    have h1 := sin_sq_add_cos_sq (Φ d)
    have h2 := h.sa
    nlinarith [sq_nonneg (s * sin (Φ d) - a * cos (Φ d))]
  have hcomb := abs_comb_le hα0 hα1 hsin0 (sin_le_one _) (h.uD_mul_vD_nonneg hd)
  rw [← hlam_eq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < lam)] at hcomb
  have hmax : max |uD a s L d| |vD a s L d| ≤ Jtv a s L d :=
    max_le (by linarith [abs_nonneg (VD a s L d)]) b2
  have : lam * |Φ'| < 1 := by linarith
  by_contra hc; push Not at hc
  have := mul_le_mul hlam2 hc (by norm_num) (by linarith)
  linarith

/-- **Lemma 16.2.2, in the variables `a`, `s`.** -/
theorem lemma_16_2_2_as {Φ : ℝ → ℝ}
    (hΦ : ∀ d ∈ Icc 0 L, Φ d ∈ Ico 0 (π / 2) ∧
      Aph a s L d * cos (Φ d) - Bph a s L d * sin (Φ d) = 1 / 2) :
    (∀ d ∈ Icc 0 L, ∃ D, HasDerivWithinAt (fun d => d + 2 * Φ d) D (Icc 0 L) d ∧ 0 < D) ∧
      StrictMonoOn (fun d => d + 2 * Φ d) (Icc 0 L) ∧
      HasDerivWithinAt (uSol a s L) 0 (Icc 0 L) L ∧ HasDerivWithinAt (vSol a s L) 0 (Icc 0 L) L ∧
      HasDerivWithinAt Φ 0 (Icc 0 L) L := by
  have hLmem : L ∈ Icc 0 L := ⟨h.L_pos.le, le_rfl⟩
  have hder : ∀ d ∈ Icc 0 L, ∃ D, HasDerivWithinAt (fun d => d + 2 * Φ d) D (Icc 0 L) d ∧
      0 < D := by
    intro d hd
    obtain ⟨Φ', hΦ', -, -, hb⟩ := h.core hΦ hd
    refine ⟨1 + 2 * Φ', ((hasDerivWithinAt_id d _).add (hΦ'.const_mul 2)), ?_⟩
    have := (abs_lt.mp hb).1
    linarith
  refine ⟨hder, ?_, ?_, ?_, ?_⟩
  · -- positive derivative on the interior gives strict increase
    have hcont : ContinuousOn (fun d => d + 2 * Φ d) (Icc 0 L) := fun d hd =>
      (hder d hd).choose_spec.1.continuousWithinAt
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 L) hcont fun d hd => ?_
    rw [interior_Icc] at hd
    obtain ⟨D, hD, hpos⟩ := hder d (Ioo_subset_Icc_self hd)
    rw [(hD.hasDerivAt (Icc_mem_nhds hd.1 hd.2)).deriv]
    exact hpos
  · have hM := (h.Mden_pos hLmem).ne'
    have := (hasDerivAt_uSol (L := L) (d := L) (a := a) h.s_ne hM).hasDerivWithinAt (s := Icc 0 L)
    rwa [(derivs_at_L (a := a) h.Sk_ne).1] at this
  · have hM := (h.Mden_pos hLmem).ne'
    have := (hasDerivAt_vSol (L := L) (d := L) (a := a) h.s_ne hM).hasDerivWithinAt (s := Icc 0 L)
    rwa [(derivs_at_L (a := a) h.Sk_ne).2.1] at this
  · obtain ⟨Φ', hΦ', hlam, hlam2, -⟩ := h.core hΦ hLmem
    obtain ⟨hu, hv, -⟩ := derivs_at_L (a := a) h.Sk_ne
    rw [hu, hv, mul_zero, mul_zero, sub_zero] at hlam
    have : Φ' = 0 := (mul_eq_zero.mp hlam).resolve_left (by linarith)
    rwa [this] at hΦ'

end Prm

/-! ## The statement in the angle `θ` -/

/-- The standing hypotheses hold on `[π/2, θ₂]` with `0 < L ≤ H_max = θ₂/2`. -/
theorem prm_of {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2) :
    Prm (-cos θ) (sin θ) L := by
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans_lt ObtuseFive.θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  exact
    { s_pos := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) hπ
      sa := by rw [neg_sq]; exact sin_sq_add_cos_sq θ
      a_nonneg := neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos]))
      a_lt := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2
      L_pos := hL0
      L_le := le_966_of hL0 hL }

/-- **Lemma 16.2.2 (Variation with the cut).** Fix `θ ∈ [π/2, θ₂]` and a length
`0 < L ≤ H_max = θ₂/2`, and let `a = -cos θ`, `s = sin θ`. For each cut `d ∈ [0, L]`, let
`u = uSol`, `v = vSol` be the solution of the moment equations (Lemma 16.1.1, see
`Prm.setup` and `Prm.unique`), and let `Φ(d) ∈ [0, π/2)` solve the phase equation (16.4),
`A cos Φ - B sin Φ = 1/2` with `A = 1/2 + a + s p`, `B = s (1 + v) - a p`, `p = s u` (the
solution exists and is unique, `Prm.phase_existsUnique`). Then `d + 2Φ` increases with strictly
positive derivative on `[0, L]` (one-sided at the ends), and at `d = L` the derivatives
`u_d`, `v_d`, `Φ_d` vanish. -/
theorem lemma_16_2_2 {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    {Φ : ℝ → ℝ}
    (hΦ : ∀ d ∈ Icc 0 L, Φ d ∈ Ico 0 (π / 2) ∧
      Aph (-cos θ) (sin θ) L d * cos (Φ d) - Bph (-cos θ) (sin θ) L d * sin (Φ d) = 1 / 2) :
    (∀ d ∈ Icc 0 L, ∃ D, HasDerivWithinAt (fun d => d + 2 * Φ d) D (Icc 0 L) d ∧ 0 < D) ∧
      StrictMonoOn (fun d => d + 2 * Φ d) (Icc 0 L) ∧
      HasDerivWithinAt (uSol (-cos θ) (sin θ) L) 0 (Icc 0 L) L ∧
      HasDerivWithinAt (vSol (-cos θ) (sin θ) L) 0 (Icc 0 L) L ∧
      HasDerivWithinAt Φ 0 (Icc 0 L) L :=
  (prm_of hθ hL0 hL).lemma_16_2_2_as hΦ

/-- **The cut derivative of the phase** (proof of Lemma 16.2.2): differentiating (16.4) at fixed
angle gives `Φ_d = (sin(θ - Φ) u_d - sin Φ v_d)/λ`, with `sλ = A sin Φ + B cos Φ` and
`λ ≥ 2`. -/
theorem phi_deriv_1622 {θ L : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    {Φ : ℝ → ℝ}
    (hΦ : ∀ d ∈ Icc 0 L, Φ d ∈ Ico 0 (π / 2) ∧
      Aph (-cos θ) (sin θ) L d * cos (Φ d) - Bph (-cos θ) (sin θ) L d * sin (Φ d) = 1 / 2)
    {d : ℝ} (hd : d ∈ Icc 0 L) :
    let lam := (Aph (-cos θ) (sin θ) L d * sin (Φ d) + Bph (-cos θ) (sin θ) L d * cos (Φ d)) /
      sin θ
    2 ≤ lam ∧ HasDerivWithinAt Φ
      ((sin (θ - Φ d) * uD (-cos θ) (sin θ) L d - sin (Φ d) * vD (-cos θ) (sin θ) L d) / lam)
      (Icc 0 L) d := by
  intro lam
  obtain ⟨Φ', hΦ', hlam, hlam2, -⟩ := (prm_of hθ hL0 hL).core hΦ hd
  refine ⟨hlam2, ?_⟩
  have e : (sin (θ - Φ d) * uD (-cos θ) (sin θ) L d - sin (Φ d) * vD (-cos θ) (sin θ) L d) / lam
      = Φ' := by
    rw [sin_sub, div_eq_iff (by linarith)]
    have : lam * Φ' = _ := hlam
    linear_combination -this
  rwa [e]

end AngledSofa.Paper.L1622
