import SofaProof.Paper.Ch16_L1621G
import SofaProof.FiveSofa.L1621Ph2
import SofaProof.FiveSofa.L1621LemLen

/-!
# Lemma 16.3.1, the moving cut: the phase angle at fixed lengths

The setting is Section 16.2: `θ ∈ [π/2, θ₂]`, `0 < L ≤ H_max = θ₂/2`, `0 ≤ d ≤ L`,
`a = −cos θ`, `s = sin θ`. At fixed `(L, d)` the phase angle `Φ` of (16.4) is
`PhT L d θ = phiOf A B`, with `A = 1/2 + a + s p`, `B = s(1 + v) − a p` and `p = s u`
(`Paper.L1622.Aph`, `Bph`; it is the unique solution in `[0, π/2)`, `Prm.phase_existsUnique`).
Its multiplier is `sλ = A sin Φ + B cos Φ`.

* `phase_static`: `0 < Φ < π/3`, `λ ≥ 2`, the phase relations `A = sλ sin Φ + ½ cos Φ`,
  `B = sλ cos Φ − ½ sin Φ`, and the half-angle bound `2sΦ ≤ a + s p` (Section 16.1.3,
  "Recovery of the angle"; with `p = s u` this is `Φ ≤ (k + p)/2`).
* `two_thirds_lt_of_cut`: on the Gerver cut `d + 2Φ = θ − L` the length exceeds `2/3`
  (Section 16.3.2, `M > 2/3`), and the cut is positive.
* `phase_theta`: the available length (16.23) at fixed `(L, d)`: `Φ` is differentiable in `θ`,
  and, given `ṗ ≤ 0` (Lemma 16.2.1) and the initial response `−s v̇ > (1 − a)/4`,
  `1 − 2Φ_θ + ṗ ≤ y/(1 + y)` with `y = (v − 1)/2` (in `θ`-units; the paper's dot is
  `∂_k = s² ∂_θ`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AngledSofa.Paper.L1631G

open Real Set Filter Topology AngledSofa.FiveSofa AngledSofa.FiveSofa.L1621
  AngledSofa.FiveSofa.Moments AngledSofa.Paper.L1622 AngledSofa.Paper.L1621G

variable {L d : ℝ}

/-- `ṗ = ∂_θ (s u)` at fixed `(L, d)` (in `θ`-units). -/
def dpA (L d θ : ℝ) : ℝ := cos θ * uT L d θ + sin θ * deriv (uT L d) θ

/-- `A = 1/2 + a + s p` of (16.4) as a function of the angle. -/
def AT (L d θ : ℝ) : ℝ := Aph (-cos θ) (sin θ) L d

/-- `B = s(1 + v) − a p` of (16.4) as a function of the angle. -/
def BT (L d θ : ℝ) : ℝ := Bph (-cos θ) (sin θ) L d

/-- The phase angle `Φ` of (16.4) at fixed `(L, d)`, as a function of the angle. -/
def PhT (L d θ : ℝ) : ℝ := phiOf (AT L d θ) (BT L d θ)

/-- The multiplier `λ`, `sλ = A sin Φ + B cos Φ`. -/
def lamT (L d θ : ℝ) : ℝ := (AT L d θ * sin (PhT L d θ) + BT L d θ * cos (PhT L d θ)) / sin θ

theorem AT_eq : AT L d = fun t => 1 / 2 + -cos t + sin t * pT L d t := by funext t; rfl

theorem BT_eq : BT L d = fun t => sin t * (1 + vT L d t) - -cos t * pT L d t := by funext t; rfl

theorem hasDerivAt_AT {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    HasDerivAt (AT L d) (sin θ + cos θ * pT L d θ + sin θ * dpA L d θ) θ := by
  have hp := (var_data hθ hL0 hL hd).1
  rw [AT_eq]
  exact ((((hasDerivAt_cos θ).neg).const_add (1 / 2)).add ((hasDerivAt_sin θ).mul hp)).congr_deriv
    (by simp only [dpA]; ring)

theorem hasDerivAt_BT {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    HasDerivAt (BT L d) (cos θ * (1 + vT L d θ) + sin θ * dYA1 L d θ 0 - sin θ * pT L d θ +
      cos θ * dpA L d θ) θ := by
  obtain ⟨hp, hv, -⟩ := var_data hθ hL0 hL hd
  rw [BT_eq]
  exact (((hasDerivAt_sin θ).mul (hv.const_add 1)).sub
    (((hasDerivAt_cos θ).neg).mul hp)).congr_deriv (by simp only [dpA, Pi.neg_apply]; ring)

/-- The phase relations (16.4) in the form `A = sλ sin Φ + ½ cos Φ`, `B = sλ cos Φ − ½ sin Φ`,
from `A cos Φ − B sin Φ = 1/2`. -/
theorem phase_rel {A B Φ s : ℝ} (hs : s ≠ 0) (hΦ : A * cos Φ - B * sin Φ = 1 / 2) :
    A = s * ((A * sin Φ + B * cos Φ) / s) * sin Φ + cos Φ / 2 ∧
      B = s * ((A * sin Φ + B * cos Φ) / s) * cos Φ - sin Φ / 2 := by
  have h1 := sin_sq_add_cos_sq Φ
  rw [mul_div_cancel₀ _ hs]
  constructor
  · linear_combination (-A) * h1 + cos Φ * hΦ
  · linear_combination (-B) * h1 - sin Φ * hΦ

/-- **The static phase data at fixed lengths** (Section 16.1.3): with `Φ = PhT`, `λ = lamT`,
`Φ ∈ [0, π/2)` solves (16.4), `0 < Φ < π/3`, `λ ≥ 2`, the phase relations, `B ≥ 2s`, and
`2sΦ ≤ a + s p` (that is `Φ ≤ (k + p)/2`). -/
theorem phase_static {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    AT L d θ * cos (PhT L d θ) - BT L d θ * sin (PhT L d θ) = 1 / 2 ∧
      0 < PhT L d θ ∧ PhT L d θ < π / 3 ∧ 2 ≤ lamT L d θ ∧
      AT L d θ = sin θ * lamT L d θ * sin (PhT L d θ) + cos (PhT L d θ) / 2 ∧
      BT L d θ = sin θ * lamT L d θ * cos (PhT L d θ) - sin (PhT L d θ) / 2 ∧
      1 / 2 < AT L d θ ∧ 2 * sin θ ≤ BT L d θ ∧
      2 * sin θ * PhT L d θ ≤ -cos θ + sin θ * (sin θ * uT L d θ) := by
  have h := prm_of hθ hL0 hL
  have hM := h.setup hd
  have hs := h.s_pos
  have hsg := h.s_ge
  have hs1 := h.s_le
  have ha0 := h.a_nonneg
  have ha1 := h.a_lt
  have hA : 1 / 2 < AT L d θ := h.Aph_gt hd
  have hB : 2 * sin θ ≤ BT L d θ := h.Bph_ge hd
  have hB0 : 0 < BT L d θ := by linarith
  obtain ⟨hΦr, hΦe⟩ := phiOf_spec hA.le hB0
  set Φ := PhT L d θ with hΦdef
  have hΦe' : AT L d θ * cos Φ - BT L d θ * sin Φ = 1 / 2 := hΦe
  replace hΦr : Φ ∈ Ico 0 (π / 2) := hΦr
  obtain ⟨E1, E2⟩ := phase_rel hs.ne' hΦe'
  set lam := lamT L d θ with hlamdef
  have hlam' : lam = (AT L d θ * sin Φ + BT L d θ * cos Φ) / sin θ := rfl
  rw [← hlam'] at E1 E2
  have hΦ0 : 0 < Φ := by
    rcases eq_or_lt_of_le hΦr.1 with e | e
    · rw [← e, cos_zero, sin_zero] at hΦe'; linarith
    · exact e
  have hsin0 : 0 < sin Φ := sin_pos_of_pos_of_lt_pi hΦ0 (by linarith [pi_pos, hΦr.2])
  -- `λ ≥ 2`
  have hlam2 : 2 ≤ lam := by
    have hid : (AT L d θ * sin Φ + BT L d θ * cos Φ - BT L d θ) * sin Φ =
        (1 - cos Φ) * (AT L d θ + 1 / 2) := by
      linear_combination (-(cos Φ) + 1) * hΦe' + AT L d θ * sin_sq_add_cos_sq Φ
    have h1 : 0 ≤ (1 - cos Φ) * (AT L d θ + 1 / 2) :=
      mul_nonneg (by linarith [cos_le_one Φ]) (by linarith)
    rw [← hid] at h1
    have h2 := nonneg_of_mul_nonneg_left h1 hsin0
    have h3 : BT L d θ ≤ sin θ * lam := by
      rw [hlam', mul_div_cancel₀ _ hs.ne']; linarith
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_left hc hs
    linarith
  -- the half-angle bound `2sΦ ≤ a + s p`
  have hu0 := h.uSol_pos hd
  have hu6 := hM.u_lt
  set hh := Φ / 2 with hhdef
  have hh0 : 0 < hh := by rw [hhdef]; linarith
  have hh1 : hh < π / 4 := by rw [hhdef]; linarith [hΦr.2]
  have hsφ : sin Φ = 2 * sin hh * cos hh := by rw [← sin_two_mul, hhdef]; ring_nf
  have hcφ : cos Φ = 2 * cos hh ^ 2 - 1 := by rw [← cos_two_mul, hhdef]; ring_nf
  have pyth := sin_sq_add_cos_sq hh
  have hc0 : 0 < cos hh := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
  have hsn0 : 0 < sin hh := sin_pos_of_pos_of_lt_pi hh0 (by linarith [pi_pos])
  have hAe : AT L d θ = 1 / 2 + -cos θ + sin θ * (sin θ * uT L d θ) := rfl
  have hBe : BT L d θ = sin θ * (1 + vT L d θ) - -cos θ * (sin θ * uT L d θ) := rfl
  have key : (-cos θ + sin θ * (sin θ * uT L d θ)) * cos hh =
      (sin θ * (1 + vT L d θ) - -cos θ * (sin θ * uT L d θ) + sin θ * lam) * sin hh := by
    rw [hsφ, hcφ] at E1 E2
    rw [hAe] at E1; rw [hBe] at E2
    linear_combination cos hh * E1 - sin hh * E2 + cos hh * pyth
  have hBv : 2 * sin θ ≤ sin θ * (1 + vT L d θ) - -cos θ * (sin θ * uT L d θ) := hB
  have k1 := half_bound_alg hs hsn0 hlam2 hBv key
  have htan : hh ≤ sin hh / cos hh := by
    rw [← tan_eq_sin_div_cos]; exact le_tan hh0.le (by linarith)
  have k2 : hh * cos hh ≤ sin hh := by rwa [le_div_iff₀ hc0] at htan
  have k3 : 4 * sin θ * hh ≤ -cos θ + sin θ * (sin θ * uT L d θ) := by
    have k4 : 4 * sin θ * (hh * cos hh) ≤ 4 * sin θ * sin hh :=
      mul_le_mul_of_nonneg_left k2 (by linarith)
    have : (4 * sin θ * hh) * cos hh ≤ (-cos θ + sin θ * (sin θ * uT L d θ)) * cos hh := by
      linarith
    exact le_of_mul_le_mul_right this hc0
  have hΦb : 2 * sin θ * Φ ≤ -cos θ + sin θ * (sin θ * uT L d θ) := by
    have : Φ = 2 * hh := by rw [hhdef]; ring
    rw [this]; linarith
  -- `Φ < π/3`
  have hΦ3 : Φ < π / 3 := by
    have k5 : sin θ * (sin θ * uT L d θ) ≤ 1 * (1 * uT L d θ) :=
      mul_le_mul hs1 (mul_le_mul_of_nonneg_right hs1 hu0.le) (by positivity) zero_le_one
    have k6 : 2 * 0.93 * Φ ≤ 2 * sin θ * Φ :=
      mul_le_mul_of_nonneg_right (by linarith) hΦ0.le
    have := pi_gt_three
    have hu6' : uT L d θ < 1 / 6 := hu6
    norm_num at k6
    linarith
  exact ⟨hΦe', hΦ0, hΦ3, hlam2, E1, E2, hA, hB, hΦb⟩

/-- **On the Gerver cut the length exceeds `2/3`, and the cut is positive** (Section 16.3.2:
`M ≥ π/4 − (k − η + p)/2 > 2/3`, and at `d = 0` the left side of the cut equation is below
`θ − L`). If `d + 2Φ = θ − L` with `0 ≤ d ≤ L`, then `L > 2/3` and `d > 0`. -/
theorem two_thirds_lt_of_cut {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) (hcut : d + 2 * PhT L d θ = θ - L) : 2 / 3 < L ∧ 0 < d := by
  have h := prm_of hθ hL0 hL
  have hM := h.setup hd
  obtain ⟨-, -, -, -, -, -, -, -, hΦb⟩ := phase_static hθ hL0 hL hd
  have hδa : -cos θ ≤ θ - π / 2 := by
    rw [← sin_sub_pi_div_two]; exact sin_le (by linarith [hθ.1])
  have k := len_final_alg h.s_ge h.s_le h.a_lt (h.uSol_pos hd) hM.u_lt hδa hΦb
  have hL1 := h.L_le
  constructor
  · linarith [hd.2]
  · linarith

/-- **The available length (16.23) at fixed lengths** (proof of Lemma 16.3.1, "The available
length", in `θ`-units). The phase angle is differentiable in `θ` at fixed `(L, d)`; if `ṗ ≤ 0`
(Lemma 16.2.1) and `−s v̇ > (1 − a)/4` (the initial response), then
`1 − 2Φ_θ + ṗ ≤ y/(1 + y)`, `y = (v − 1)/2`. -/
theorem phase_theta {θ : ℝ} (hθ : θ ∈ Icc (π / 2) θ₂) (hL0 : 0 < L) (hL : L ≤ θ₂ / 2)
    (hd : d ∈ Icc 0 L) :
    HasDerivAt (PhT L d) (deriv (PhT L d) θ) θ ∧
      (dpA L d θ ≤ 0 → (1 + cos θ) / 4 < -(sin θ * dYA1 L d θ 0) →
        1 - 2 * deriv (PhT L d) θ + dpA L d θ ≤
          (vT L d θ - 1) / 2 / (1 + (vT L d θ - 1) / 2)) := by
  have h := prm_of hθ hL0 hL
  have hM := h.setup hd
  have hs := h.s_pos
  have hA := hasDerivAt_AT hθ hL0 hL hd
  have hB := hasDerivAt_BT hθ hL0 hL hd
  obtain ⟨hΦe, hΦ0, hΦ3, hlam2, E1, E2, hA1, hB2, -⟩ := phase_static hθ hL0 hL hd
  have hB0 : 0 < BT L d θ := by linarith
  have hΦd : DifferentiableAt ℝ (PhT L d) θ :=
    differentiableAt_phiOf hA.differentiableAt hB.differentiableAt hA1.le hB0
  have hΦ := hΦd.hasDerivAt
  refine ⟨hΦ, fun hdp hdv => ?_⟩
  set dφ := deriv (PhT L d) θ with hdφ
  -- the multiplier is differentiable
  have hlamd : DifferentiableAt ℝ (lamT L d) θ := by
    have e : lamT L d = fun t => (AT L d t * sin (PhT L d t) + BT L d t * cos (PhT L d t)) /
        sin t := rfl
    rw [e]
    exact ((hA.differentiableAt.mul (hΦd.sin)).add (hB.differentiableAt.mul hΦd.cos)).div
      (differentiableAt_sin) hs.ne'
  have hlam := hlamd.hasDerivAt
  set dlam := deriv (lamT L d) θ with hdlam
  -- the phase relations hold near `θ`
  have hev : ∀ᶠ t in 𝓝 θ, 1 / 2 < AT L d t ∧ 0 < BT L d t ∧ sin t ≠ 0 := by
    have e1 := hA.continuousAt.eventually (lt_mem_nhds hA1)
    have e2 := hB.continuousAt.eventually (lt_mem_nhds hB0)
    have e3 := continuous_sin.continuousAt.eventually (isOpen_ne.mem_nhds hs.ne')
    filter_upwards [e1, e2, e3] with t h1 h2 h3 using ⟨h1, h2, h3⟩
  have hrel : ∀ᶠ t in 𝓝 θ,
      AT L d t = sin t * lamT L d t * sin (PhT L d t) + cos (PhT L d t) / 2 ∧
      BT L d t = sin t * lamT L d t * cos (PhT L d t) - sin (PhT L d t) / 2 := by
    filter_upwards [hev] with t ht
    exact phase_rel ht.2.2 (phiOf_spec ht.1.le ht.2.1).2
  -- differentiate the two relations
  have hR1 := ((hasDerivAt_sin θ).mul hlam).mul hΦ.sin |>.add (hΦ.cos.div_const 2)
  have hR2 := ((hasDerivAt_sin θ).mul hlam).mul hΦ.cos |>.sub (hΦ.sin.div_const 2)
  have D1 := hA.unique (hR1.congr_of_eventuallyEq (hrel.mono fun t ht => ht.1))
  have D2 := hB.unique (hR2.congr_of_eventuallyEq (hrel.mono fun t ht => ht.2))
  -- the static facts for `phase1623_alg`
  have hu0 := h.uSol_pos hd
  have hv1 := h.one_lt_v hd
  have hpl := h.p_le hd
  have hsL1 : sin L ≤ 1 := sin_le_one L
  have hvu : -cos θ * uT L d θ ≤ vT L d θ - 1 := by
    have h1 : (vSol (-cos θ) (sin θ) L d - 1) * sin L ≤ vSol (-cos θ) (sin θ) L d - 1 :=
      mul_le_of_le_one_right (by linarith) hsL1
    have h2 : -cos θ * uT L d θ ≤ sin θ * uT L d θ :=
      mul_le_mul_of_nonneg_right (by linarith [h.a_lt, h.s_ge]) hu0.le
    have : sin θ * uT L d θ ≤ vT L d θ - 1 := le_trans hpl h1
    linarith
  have h2av : 2 * -cos θ * vT L d θ < 1 + uT L d θ := by
    have := hM.two_av_lt
    rwa [L1622.Y1_zero] at this
  have hφs : 0 < sin (PhT L d θ) := sin_pos_of_pos_of_lt_pi hΦ0 (by linarith [pi_pos])
  have hφc : 0 < cos (PhT L d θ) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hcθ : cos θ ≤ 0 := by linarith [h.a_nonneg]
  have D1' : sin θ + cos θ * pT L d θ + sin θ * dpA L d θ =
      cos θ * lamT L d θ * sin (PhT L d θ) + sin θ * dlam * sin (PhT L d θ) +
        sin θ * lamT L d θ * cos (PhT L d θ) * dφ - sin (PhT L d θ) * dφ / 2 := by
    rw [D1]; simp only [Pi.mul_apply]; ring
  have D2' : cos θ * (1 + vT L d θ) + sin θ * dYA1 L d θ 0 - sin θ * pT L d θ +
      cos θ * dpA L d θ =
      cos θ * lamT L d θ * cos (PhT L d θ) + sin θ * dlam * cos (PhT L d θ) -
        sin θ * lamT L d θ * sin (PhT L d θ) * dφ - cos (PhT L d θ) * dφ / 2 := by
    rw [D2]; simp only [Pi.mul_apply]; ring
  have E1' : 1 / 2 + -cos θ + sin θ * pT L d θ =
      sin θ * lamT L d θ * sin (PhT L d θ) + cos (PhT L d θ) / 2 := E1
  have E2' : sin θ * (1 + vT L d θ) - -cos θ * pT L d θ =
      sin θ * lamT L d θ * cos (PhT L d θ) - sin (PhT L d θ) / 2 := E2
  exact phase1623_alg (s := sin θ) (cθ := cos θ) (u := uT L d θ) h.s_ge (sin_sq_add_cos_sq θ)
    hcθ h.a_lt hφs hφc (sin_sq_add_cos_sq _) (cos_le_one _)
    (l1621_half_angle hΦ0 hΦ3 h.s_ge) rfl hu0 hv1.le hvu h2av E1' E2' D1' D2' hdp hdv

end AngledSofa.Paper.L1631G
