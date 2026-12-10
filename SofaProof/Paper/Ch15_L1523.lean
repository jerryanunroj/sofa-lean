import SofaProof.Theta3.Speed
import SofaProof.ThreePhase.Theta2

/-!
# Lemma 15.2.3 (Signs at the trial speeds)

With `Θ(a) = arccos(-a)` and the excess time `H₃(θ, u) = φ(θ, u) + s J₃(u) - θ/2`
(`Theta3.H3`, (15.11)):

`H₃(Θ(4/5), √3) < 0`,  `H₃(Θ(1/3), 2) < 0 < H₃(Θ(1/√8), 2)`   (15.16).

The first sign is `Theta3.sqrt3_lt_Uspeed_θR` (through `Theta3.H3_neg_iff`).  For the speed `2`
we show that the sign of `H₃(θ, 2)` is the sign of `Γ₂(θ) = s C₀(h₂) - (1 - d) S₁(h₂)`
(`H3_two_neg_of_Γ₂_neg`, `H3_two_pos_of_Γ₂_pos`): the trial switch at speed `2` is `t₂`
(`trialSwitch_two`), and `Γ₂ = D(h₂) - S₁(h₂)`.  The second sign is then
`ThreePhaseMatch.Γ₂_arccos_third_neg`.  The third is new: at `Θ(1/√8)` we have `κ₃² = -1/7`,
and `h₂ < π/4 < T`, where `T = arctan(k x)/k` is the meeting time (`ThreePhaseMatch.Tm`), with
`k = 1/√7` and `k x = 1/(3√2 - 1)`.  Then `Γ₂ > 0` by `ThreePhaseMatch.pos_of_lt_Tm`.  This
route is a direct numerical check, not the paper's energy/variance argument.
-/

noncomputable section

namespace AngledSofa

namespace Ch15

open Real Set ThreePhaseMatch Theta3

section Two

variable {θ : ℝ} (hθ1 : π / 2 < θ) (hθ2 : θ < π)
include hθ1 hθ2

/-- The trial switch at speed `2` is `t₂`, the root of `F₂`. -/
theorem trialSwitch_two : trialSwitch θ 2 = tTwo θ := by
  have hs := sin_pos' hθ1 hθ2
  have hb := bb_pos hθ1 hθ2
  obtain ⟨ht, hF⟩ := trialSwitch_spec hθ1 hθ2 (u := 2) (by norm_num)
  have hF' : F₂ θ (trialSwitch θ 2) = 0 := by
    rw [← hF]; unfold F₂ Fu; ring
  have hπ : θ / 2 < π / 2 := by linarith
  exact (F₂_strictAntiOn hs hb).injOn ⟨ht.1.le, (ht.2.trans hπ).le⟩
    ⟨(tTwo_pos hθ1 hθ2).le, (tTwo_lt_pi_div_two hθ1 hθ2).le⟩ (hF'.trans (F₂_tTwo hθ1 hθ2).symm)

/-- `H₃(θ, 2) = s (J₃(2) - J₃(Z_*(h₂)))`, and `Γ₂ = D(h₂) - S₁(h₂)`. -/
theorem H3_two_eq :
    H3 θ 2 = sin θ * (J3 θ 2 - J3 θ (Zm θ (hTwo θ))) ∧
      Γ₂ θ = Dm θ (hTwo θ) - S₁ θ (hTwo θ) := by
  have hh : hTwo θ ∈ Icc 0 (θ / 2) :=
    ⟨(hTwo_pos hθ1 hθ2).le, (hTwo_lt_half hθ1 hθ2).le⟩
  have hJ := J3_Zm hθ1 hθ2 hh
  refine ⟨?_, ?_⟩
  · unfold H3
    rw [trialSwitch_two hθ1 hθ2]
    unfold hTwo at hJ ⊢
    linarith
  · unfold Γ₂ Dm hTwo; ring

omit hθ1 hθ2 in
theorem Q3_two_pos (hc : -(5 / 6) < cos θ) : 0 < Q3 θ 2 := by
  unfold Q3 bb dd; linarith

/-- If `Γ₂(θ) < 0` then `H₃(θ, 2) < 0`. -/
theorem H3_two_neg_of_Γ₂_neg (hΓ : Γ₂ θ < 0) : H3 θ 2 < 0 := by
  have hh : hTwo θ ∈ Icc 0 (θ / 2) :=
    ⟨(hTwo_pos hθ1 hθ2).le, (hTwo_lt_half hθ1 hθ2).le⟩
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_pos hθ1 hθ2 hh
  obtain ⟨hH, hG⟩ := H3_two_eq hθ1 hθ2
  have hZ : 2 < Zm θ (hTwo θ) := by
    unfold Zm
    have : 1 < S₁ θ (hTwo θ) / Dm θ (hTwo θ) := by rw [lt_div_iff₀ hD]; linarith
    linarith
  have := J3_lt hθ1 hθ2 (by norm_num) hZ (Q3_Zm_pos hθ1 hθ2 hh)
  rw [hH]
  nlinarith

/-- If `Γ₂(θ) > 0` and `Q(2) > 0` then `H₃(θ, 2) > 0`. -/
theorem H3_two_pos_of_Γ₂_pos (hQ : 0 < Q3 θ 2) (hΓ : 0 < Γ₂ θ) : 0 < H3 θ 2 := by
  have hh : hTwo θ ∈ Icc 0 (θ / 2) :=
    ⟨(hTwo_pos hθ1 hθ2).le, (hTwo_lt_half hθ1 hθ2).le⟩
  have hs := sin_pos' hθ1 hθ2
  have hD := Dm_pos hθ1 hθ2 hh
  obtain ⟨hH, hG⟩ := H3_two_eq hθ1 hθ2
  have hZ : Zm θ (hTwo θ) < 2 := by
    unfold Zm
    have : S₁ θ (hTwo θ) / Dm θ (hTwo θ) < 1 := by rw [div_lt_iff₀ hD]; linarith
    linarith
  have := J3_lt hθ1 hθ2 (one_le_Zm hθ1 hθ2 hh) hZ hQ
  rw [hH]
  nlinarith

end Two

/-! ## The angle `Θ(1/√8)` -/

/-- `Θ(1/√8) = arccos(-1/√8)`. -/
def thetaR8 : ℝ := arccos (-(1 / √8))

theorem r8_sq : (1 / √8) ^ 2 = 1 / 8 := by
  rw [div_pow, sq_sqrt (by norm_num)]; norm_num

theorem r8_bounds : 0.35355339 < 1 / √8 ∧ 1 / √8 < 0.3535534 := by
  have h := r8_sq
  have h0 : 0 < 1 / √8 := by positivity
  constructor <;> nlinarith

theorem cos_thetaR8 : cos thetaR8 = -(1 / √8) := by
  obtain ⟨r1, r2⟩ := r8_bounds
  exact cos_arccos (by linarith) (by linarith)

theorem thetaR8_mem : π / 2 < thetaR8 ∧ thetaR8 < π := by
  obtain ⟨r1, r2⟩ := r8_bounds
  constructor
  · by_contra h
    have := arccos_le_pi_div_two.1 (not_lt.1 h)
    linarith
  · exact arccos_lt_pi.2 (by linarith)

theorem sin_thetaR8_sq : sin thetaR8 ^ 2 = 7 / 8 := by
  have := sin_sq_add_cos_sq thetaR8
  rw [cos_thetaR8, neg_sq, r8_sq] at this
  linarith

theorem kappa3Sq_thetaR8 : kappa3Sq thetaR8 = -(1 / 7) := by
  unfold kappa3Sq
  rw [cos_thetaR8, neg_sq, r8_sq, sin_thetaR8_sq]
  norm_num

/-- `tan 0.29693 < 0.30832`. -/
theorem tan_upper : tan 0.29693 < 0.30832 := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 0.29693 := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : 0 < y := by rw [hy]; norm_num
  have hy1 : |y| ≤ 1 := by rw [abs_of_pos hy0, hy]; norm_num
  have hs := (abs_le.1 (sin_bound hy1)).2
  have hc := (abs_le.1 (cos_bound hy1)).1
  rw [abs_of_pos hy0] at hs hc
  have hcpos : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by
    rw [hy]; linarith [pi_gt_three]⟩
  rw [tan_eq_sin_div_cos, div_lt_iff₀ hcpos]
  have h1 : sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 100 := by linarith
  have h2 : 1 - y ^ 2 / 2 - y ^ 4 * (5 / 96) ≤ cos y := by linarith
  have h3 : y - y ^ 3 / 6 + y ^ 5 / 100 < 0.30832 * (1 - y ^ 2 / 2 - y ^ 4 * (5 / 96)) := by
    rw [hy]; norm_num
  nlinarith

/-- The meeting time at `Θ(1/√8)` exceeds `π/4`. -/
theorem Tm_thetaR8_gt : π / 4 < Tm thetaR8 := by
  obtain ⟨h1, h2⟩ := thetaR8_mem
  obtain ⟨r1, r2⟩ := r8_bounds
  have hK := kappa3Sq_thetaR8
  have hs0 := sin_pos' h1 h2
  have hs2 := sin_thetaR8_sq
  have hsb : 0.935414 < sin thetaR8 := by nlinarith
  have hd : dd thetaR8 = 1 / √8 - 1 / 2 := by unfold dd; rw [cos_thetaR8]; ring
  rw [Tm_eq (by rw [hK]; norm_num), hK, neg_neg, hd]
  set k := √(1 / 7) with hk
  have hk0 : 0 < k := by positivity
  have hk2 : k ^ 2 = 1 / 7 := sq_sqrt (by norm_num)
  have hkb : 0.377964 < k := by nlinarith
  have hkb' : k < 0.377965 := by nlinarith
  set x := sin thetaR8 / (1 - (1 / √8 - 1 / 2)) with hx
  have hden : 0 < 1 - (1 / √8 - 1 / 2) := by linarith
  have hxb : 0.81592 < x := by
    rw [hx, lt_div_iff₀ hden]; nlinarith
  have hkx : 0.30832 < k * x := by nlinarith
  have hpi := pi_lt_d4
  have hy : k * (π / 4) < 0.29693 := by nlinarith [pi_pos]
  have htan : tan 0.29693 < k * x := tan_upper.trans hkx
  have := arctan_lt_arctan_iff.2 htan
  rw [arctan_tan (by linarith [pi_pos]) (by linarith [pi_gt_three])] at this
  rw [lt_div_iff₀ hk0]
  linarith

/-- `h₂ < π/4` at `Θ(1/√8)`. -/
theorem hTwo_thetaR8_lt : hTwo thetaR8 < π / 4 := by
  obtain ⟨h1, h2⟩ := thetaR8_mem
  obtain ⟨r1, r2⟩ := r8_bounds
  set θ := thetaR8 with hθ
  have hs := sin_pos' h1 h2
  have hb : 0 < bb θ := bb_pos h1 h2
  have hc : cos θ = -(1 / √8) := cos_thetaR8
  set r := 1 / √8 with hr
  have hr2 : r ^ 2 = 1 / 8 := r8_sq
  set p := cos (θ / 2) with hp
  set q := sin (θ / 2) with hq
  have hp0 : 0 < p := cos_half_pos h1 h2
  have hq0 : 0 < q := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hcθ : cos θ = 2 * p ^ 2 - 1 := by rw [hp, ← cos_two_mul]; ring_nf
  have hsθ : sin θ = 2 * q * p := by rw [hp, hq, ← sin_two_mul]; ring_nf
  have hpq : q ^ 2 + p ^ 2 = 1 := sin_sq_add_cos_sq _
  have hp2 : p ^ 2 = (1 - r) / 2 := by linarith
  have hq2 : q ^ 2 = (1 + r) / 2 := by linarith
  have hpb : p < 0.568528 := by nlinarith
  have hqb : 0.822664 < q := by nlinarith
  have h22 : 0.7071067 < √2 / 2 := by
    rw [lt_div_iff₀ (by norm_num), lt_sqrt (by norm_num)]; norm_num
  -- `F₂(θ/2 - π/4) = (√2/2) E - 1/2` with `E` linear in `p`, `q`
  have hF : 0 < F₂ θ (θ / 2 - π / 4) := by
    unfold F₂ bb
    simp only [cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four]
    rw [hc, hsθ, ← hp, ← hq]
    have expand : (1 / 2 - -r) * (p * (√2 / 2) + q * (√2 / 2)) -
          2 * (2 * q * p) * (q * (√2 / 2) - p * (√2 / 2)) - 1 / 2 =
        √2 / 2 * (-(p * (3 / 2 + r)) + q * (5 / 2 - r)) - 1 / 2 := by
      linear_combination (√2 / 2) * (-(4 * p)) * hq2 + (√2 / 2) * (4 * q) * hp2
    rw [expand]
    have hE : 0.7120 < -(p * (3 / 2 + r)) + q * (5 / 2 - r) := by nlinarith
    nlinarith
  have ht0 : 0 ≤ θ / 2 - π / 4 := by linarith
  have ht1 : θ / 2 - π / 4 ≤ π / 2 := by linarith [pi_pos]
  have : θ / 2 - π / 4 < tTwo θ := by
    by_contra hle
    push Not at hle
    have := (F₂_strictAntiOn hs hb).antitoneOn
      ⟨(tTwo_pos h1 h2).le, (tTwo_lt_pi_div_two h1 h2).le⟩ ⟨ht0, ht1⟩ hle
    rw [F₂_tTwo h1 h2] at this
    linarith
  unfold hTwo
  linarith

theorem Γ₂_thetaR8_pos : 0 < Γ₂ thetaR8 := by
  obtain ⟨h1, h2⟩ := thetaR8_mem
  obtain ⟨r1, r2⟩ := r8_bounds
  have hc : -(1 / 2) < cos thetaR8 := by rw [cos_thetaR8]; linarith
  have hT := hTwo_thetaR8_lt
  have hT' : thetaR8 / 2 - tTwo thetaR8 < π / 4 := hT
  exact pos_of_lt_Tm h1 h2 hc (hTwo_pos h1 h2).le (by linarith [pi_pos, hT'])
    (hT.trans Tm_thetaR8_gt)

/-- **Lemma 15.2.3 (Signs at the trial speeds)**, (15.16), with `Θ(a) = arccos(-a)`:
`H₃(Θ(4/5), √3) < 0` and `H₃(Θ(1/3), 2) < 0 < H₃(Θ(1/√8), 2)`. -/
theorem lemma_15_2_3 :
    H3 (arccos (-(4 / 5))) √3 < 0 ∧ H3 (arccos (-(1 / 3))) 2 < 0 ∧
      0 < H3 (arccos (-(1 / √8))) 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hR1 : π / 2 < θR := by
      by_contra h
      have := arccos_le_pi_div_two.1 (not_lt.1 h)
      norm_num at this
    have hR2 : θR < π := arccos_lt_pi.2 (by norm_num)
    have h3 : (1 : ℝ) ≤ √3 := by rw [one_le_sqrt]; norm_num
    have hQ : 0 < Q3 θR √3 := by
      unfold Q3; rw [bb_θR, dd_θR, sq_sqrt (by norm_num)]; norm_num
    exact (H3_neg_iff hR1 hR2 h3 hQ).2 sqrt3_lt_Uspeed_θR
  · obtain ⟨h1, h2⟩ := arccos_third_bounds
    exact H3_two_neg_of_Γ₂_neg h1 h2 Γ₂_arccos_third_neg
  · obtain ⟨h1, h2⟩ := thetaR8_mem
    obtain ⟨r1, r2⟩ := r8_bounds
    show 0 < H3 thetaR8 2
    exact H3_two_pos_of_Γ₂_pos h1 h2
      (Q3_two_pos (by rw [cos_thetaR8]; linarith)) Γ₂_thetaR8_pos

end Ch15

end AngledSofa
