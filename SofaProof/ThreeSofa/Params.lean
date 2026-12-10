import SofaProof.ThreeSofa.Main
import SofaProof.Theta3.Main

/-!
# (T1) and (T2) on `[θ₂, θc]` (Theorem 13.6.1(d))

* **(T1)** `0 < G₁ ≤ 1`.  With `U = 1 + G₁` the matched speed, `U > 1` at every match and
  `G₁ ≤ 1` is `m₂ ≥ 0`, which holds for `θ ≥ θ₂` (Theorem 13.6.1(b)).
* **(T2)** `F < 1` on the core.  For `θ < 2π/3` it is the first disjunct.  For
  `2π/3 ≤ θ ≤ β = arccos (-3/4)` we argue as in the paper's core bound (proof of
  Theorem 13.6.1(d)), but with the conserved quantity of the middle equations in place of the
  time comparison:
  - the middle equations `s F' = (1 + G)/2 + c F`, `s G' = -((1 + F)/2 + c G)` are
    Hamiltonian, so `Φ = 2(F + G) + F² + G² + 4c F G` is constant (`Phi_const`), equal to
    `2G₁ + G₁²` at the junction `(F, G) = (0, G₁)`;
  - where `F = 1`, `Φ = 3 - 4d g + g² ≥ 3 - 4d²` (`d = -c - 1/2`);
  - the matching equation (13.11) reads `G₁ (s C₀(h) + d S₁(h)) = S₁(h)` (`G1_mul_Dm`), and with
    `S₁ ≤ h C₀` (`κ₃² ≥ 0`) and `h ≤ h₂(θ) ≤ h₂(2π/3) < π/4` (from `G₁ ≤ 1`) this gives
    `G₁ < 0.92`, hence `2G₁ + G₁² < 3 - 4d²`.
  This is the inequality `U < U_* = 2√(1 - d²)` of the paper's core bound.

The only parameter input is `θc ≤ β`, which `Theta3.θc_lt_β` proves from `G3StrictAnti` and
`GapNegAtβ`.
-/

noncomputable section

namespace AngledSofa.ThreeSofa

open Real Set

/-- `θ₂ ≤ θ ≤ β` lies in `I₃`. -/
theorem mem_range_of_le {θ : ℝ} (h2 : θ₂ ≤ θ) (hβ : θ ≤ Theta3.β) : θ ∈ threePhaseRange :=
  ⟨θ₂_mem.1.trans h2, hβ.trans Theta3.β_le_θR⟩

namespace Hyp

variable {θ t₁ : ℝ} (H : Hyp θ t₁)
include H

theorem eq_angle : t₁ = threePhaseAngle θ :=
  (ThreePhaseMatch.existsUnique_of_obtuse H.gt H.lt).unique H.spec
    (ThreePhaseMatch.threePhaseAngle_spec H.gt H.lt)

theorem sin_t1_pos : 0 < sin t₁ :=
  sin_pos_of_pos_of_lt_pi H.t1_pos (by linarith [H.t1_lt, H.lt, pi_pos])

/-- `s sin t₁ G₁ = b cos t₁ - 1/2 - s sin t₁`, i.e. `G₁ = U - 1`. -/
theorem G1_mul :
    sin θ * sin t₁ * G1 θ t₁ = ThreePhaseMatch.bb θ * cos t₁ - 1 / 2 - sin θ * sin t₁ := by
  have h := ThreePhaseMatch.one_sub_G_mul H.gt H.lt H.t1_pos (by linarith [H.t1_lt, H.lt, pi_pos])
  unfold ThreePhaseMatch.F₂ at h
  unfold G1
  linear_combination (-1 : ℝ) * h

/-- **The matching equation (13.11)** as `G₁ (s C₀(h) + d S₁(h)) = S₁(h)`. -/
theorem G1_mul_Dm : G1 θ t₁ * ThreePhaseMatch.Dm θ (hh θ t₁) = S₁ θ (hh θ t₁) := by
  have hP := ((ThreePhaseMatch.spec_iff H.gt H.lt).1 H.spec).2
  unfold ThreePhaseMatch.Pm at hP
  have hG := H.G1_mul
  have hσ : 0 < sin θ * sin t₁ := mul_pos H.sin_pos H.sin_t1_pos
  have : sin θ * sin t₁ * (G1 θ t₁ * ThreePhaseMatch.Dm θ (hh θ t₁) - S₁ θ (hh θ t₁)) = 0 := by
    unfold hh
    linear_combination hP + ThreePhaseMatch.Dm θ (θ / 2 - t₁) * hG
  have := (mul_eq_zero.1 this).resolve_left hσ.ne'
  linarith

/-- `G₁ > 0`: the matched speed exceeds one (proof of Theorem 13.6.1(a)). -/
theorem G1_pos : 0 < G1 θ t₁ := by
  have h := Theta3.one_lt_Fu H.gt H.lt
  rw [← H.eq_angle] at h
  unfold Theta3.Fu at h
  have hσ : 0 < sin θ * sin t₁ := mul_pos H.sin_pos H.sin_t1_pos
  have hG := H.G1_mul
  by_contra hle
  push Not at hle
  nlinarith

/-- `G₁ ≤ 1` for `θ ≥ θ₂` in `I₃` (Theorem 13.6.1(b): `m₂ ≥ 0`). -/
theorem G1_le_one (hθ : θ ∈ threePhaseRange) (h2 : θ₂ ≤ θ) : G1 θ t₁ ≤ 1 := by
  have hm : 0 ≤ ThreePhaseMatch.m₂ θ := by
    rcases h2.lt_or_eq with h | h
    · exact (m₂_pos_of_gt hθ h).le
    · rw [← h, m₂_θ₂]
  unfold ThreePhaseMatch.m₂ at hm
  rw [← H.eq_angle] at hm
  unfold G1
  linarith

/-! ## The conserved quantity of the middle equations -/

/-- `Φ = 2(F + G) + F² + G² + 4c F G` along the middle phase. -/
def Phi (θ t₁ ξ : ℝ) : ℝ :=
  2 * (Fm θ t₁ ξ + Gm θ t₁ ξ) + Fm θ t₁ ξ ^ 2 + Gm θ t₁ ξ ^ 2 +
    4 * cos θ * Fm θ t₁ ξ * Gm θ t₁ ξ

theorem hasDerivAt_Phi (ξ : ℝ) : HasDerivAt (Phi θ t₁) 0 ξ := by
  have hF := H.hasDerivAt_Fm ξ
  have hG := H.hasDerivAt_Gm ξ
  have h := ((((hF.add hG).const_mul 2).add (hF.pow 2)).add (hG.pow 2)).add
    ((hF.const_mul (4 * cos θ)).mul hG)
  refine h.congr_deriv ?_
  have hs := H.sin_ne
  field_simp
  ring

theorem Phi_const (ξ : ℝ) : Phi θ t₁ ξ = 2 * G1 θ t₁ + G1 θ t₁ ^ 2 := by
  have hc : ∀ x, Phi θ t₁ x = Phi θ t₁ (-hh θ t₁) := fun x =>
    is_const_of_deriv_eq_zero (fun y => (H.hasDerivAt_Phi y).differentiableAt)
      (fun y => (H.hasDerivAt_Phi y).deriv) x _
  have e0 : Fm θ t₁ (-hh θ t₁) = 0 := by rw [Fm, H.Am_neg_h, sub_self, zero_div]
  have e1 : Gm θ t₁ (-hh θ t₁) = G1 θ t₁ := by rw [Gm, neg_neg, H.Am_h, G1]
  rw [hc, Phi, e0, e1]
  ring

/-- If `2G₁ + G₁² < 3 - 4d²`, the middle arm `F` never reaches one after the junction. -/
theorem Fm_lt_one_of (hU : 2 * G1 θ t₁ + G1 θ t₁ ^ 2 < 3 - 4 * (-cos θ - 1 / 2) ^ 2)
    {ξ : ℝ} (hξ : -hh θ t₁ ≤ ξ) : Fm θ t₁ ξ < 1 := by
  by_contra hle
  push Not at hle
  have e0 : Fm θ t₁ (-hh θ t₁) = 0 := by rw [Fm, H.Am_neg_h, sub_self, zero_div]
  have hcont : Continuous (Fm θ t₁) :=
    continuous_iff_continuousAt.2 fun x => (H.hasDerivAt_Fm x).continuousAt
  obtain ⟨η, -, hη⟩ := intermediate_value_Icc hξ hcont.continuousOn
    (show (1 : ℝ) ∈ Icc (Fm θ t₁ (-hh θ t₁)) (Fm θ t₁ ξ) from ⟨by rw [e0]; norm_num, hle⟩)
  have hP := H.Phi_const η
  rw [Phi, hη] at hP
  nlinarith [sq_nonneg (Gm θ t₁ η + 2 * cos θ + 1)]

/-- **(T2) for `2π/3 ≤ θ ≤ β`**, from `G₁ ≤ 1`. -/
theorem T2_of_ge (h1' : G1 θ t₁ ≤ 1) (hθa : 2 * π / 3 ≤ θ) (hθb : -(3 / 4) ≤ cos θ) :
    T2 θ t₁ := by
  have hc : cos θ ≤ -(1 / 2) := by
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) H.lt.le hθa
    rwa [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at this
  have hs := H.sin_pos
  have hsc := sin_sq_add_cos_sq θ
  -- `κ₃² ≥ 0`
  have hK : 0 ≤ kappa3Sq θ := by
    unfold kappa3Sq
    apply div_nonneg (by nlinarith) (by positivity)
  -- `h < π/4`
  have hT : ThreePhaseMatch.tTwo θ ≤ t₁ := by
    by_contra hlt
    push Not at hlt
    have hb : 0 < ThreePhaseMatch.bb θ := by unfold ThreePhaseMatch.bb; linarith
    have h0 := ThreePhaseMatch.F₂_strictAntiOn hs hb
      ⟨H.t1_pos.le, by linarith [H.t1_lt, H.lt]⟩
      ⟨(ThreePhaseMatch.tTwo_pos H.gt H.lt).le, (ThreePhaseMatch.tTwo_lt_pi_div_two H.gt H.lt).le⟩ hlt
    rw [ThreePhaseMatch.F₂_tTwo H.gt H.lt] at h0
    have hG := H.G1_mul
    unfold ThreePhaseMatch.F₂ at h0
    have hσ := mul_pos hs H.sin_t1_pos
    nlinarith
  have hh2 : ThreePhaseMatch.hTwo θ ≤ ThreePhaseMatch.hTwo (2 * π / 3) := by
    rcases hθa.lt_or_eq with h | h
    · exact (ThreePhaseMatch.hTwo_strictAnti (by linarith [pi_pos]) h H.lt (by
        rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num)).le
    · rw [h]
  have hhq : hh θ t₁ < 0.7854 := by
    have h3 := ThreePhaseMatch.hTwo_two_pi_div_three_lt
    have h4 := pi_lt_d4
    unfold ThreePhaseMatch.hTwo at h3 hh2
    unfold hh
    norm_num at h4 ⊢
    linarith
  -- the matching equation and `S₁ ≤ h C₀`
  have hm := H.G1_mul_Dm
  unfold ThreePhaseMatch.Dm ThreePhaseMatch.dd at hm
  have hSle := ThreePhaseMatch.S₁_le_mul_C₀ hK H.hh_pos.le
  have hC := ThreePhaseMatch.C₀_pos_of_nonneg (h := hh θ t₁) hK
  have hG0 := H.G1_pos
  set G := G1 θ t₁
  set C := C₀ θ (hh θ t₁)
  set S := S₁ θ (hh θ t₁)
  set d := -cos θ - 1 / 2 with hd
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 / 4 := by linarith
  -- `G s ≤ h (1 - d G)`
  have h1d : 0 < 1 - d * G := by nlinarith
  have hGs : G * sin θ * C ≤ hh θ t₁ * C * (1 - d * G) := by nlinarith
  have hGs' : G * sin θ ≤ hh θ t₁ * (1 - d * G) := by
    by_contra hlt; push Not at hlt; nlinarith
  -- `s ≥ 1.26 + 0.8 c`
  have hsl : 1.26 + 0.8 * cos θ ≤ sin θ := by
    nlinarith [mul_nonneg (show 0 ≤ cos θ + 3 / 4 by linarith) (show 0 ≤ -(1 / 2) - cos θ by linarith)]
  have hG92 : G < 0.92 := by nlinarith
  refine Or.inr fun t ht => ?_
  rw [H.FF_mid (by linarith [ht.2]) (by linarith [ht.1])]
  refine H.Fm_lt_one_of (by nlinarith) ?_
  unfold hh; linarith [ht.2]

end Hyp

/-- **Theorem 13.6.1(d), (T1)** on `I₃ ∩ [θ₂, ∞)`. -/
theorem T1_of_mem {θ t₁ : ℝ} (hθ : θ ∈ threePhaseRange) (h2 : θ₂ ≤ θ)
    (hs : ThreePhaseSpec θ t₁) : T1 θ t₁ := by
  obtain ⟨hgt, hlt, -⟩ := ThreePhaseMatch.mem_range_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  exact ⟨H.G1_pos, H.G1_le_one hθ h2⟩

/-- **Theorem 13.6.1(d), (T2)** on `[θ₂, β]`. -/
theorem T2_of_le_β {θ t₁ : ℝ} (h2 : θ₂ ≤ θ) (hβ : θ ≤ Theta3.β) (hs : ThreePhaseSpec θ t₁) :
    T2 θ t₁ := by
  have hθ := mem_range_of_le h2 hβ
  obtain ⟨hgt, hlt, -⟩ := ThreePhaseMatch.mem_range_bounds hθ
  have H : Hyp θ t₁ := ⟨hgt, hlt, hs⟩
  rcases lt_or_ge θ (2 * π / 3) with h | h
  · exact Or.inl h
  · refine H.T2_of_ge (H.G1_le_one hθ h2) h ?_
    have := cos_le_cos_of_nonneg_of_le_pi H.θ_pos.le Theta3.β_lt_pi.le hβ
    rwa [Theta3.cos_β] at this

/-- **(T1) on `[θ₂, θc]`**, the form used by `ObtuseBoundsRest.three`. -/
theorem T1_on (hθc : θc ≤ Theta3.β) :
    ∀ θ t₁, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ → T1 θ t₁ :=
  fun _ _ h2 hc hs => T1_of_mem (mem_range_of_le h2 (hc.trans hθc)) h2 hs

/-- **(T2) on `[θ₂, θc]`**, the form used by `ObtuseBoundsRest.three`. -/
theorem T2_on (hθc : θc ≤ Theta3.β) :
    ∀ θ t₁, θ₂ ≤ θ → θ ≤ θc → ThreePhaseSpec θ t₁ → T2 θ t₁ :=
  fun _ _ h2 hc hs => T2_of_le_β h2 (hc.trans hθc) hs

end AngledSofa.ThreeSofa
