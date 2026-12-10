import SofaProof.Obtuse.PatternI.P2086End2
import SofaProof.Obtuse.PatternI.S1957Arms

/-!
# Section 20.8: Proposition 20.8.6 (one zero per arm)

* `core_contra`: an extra zero at the end with the smaller remaining height contradicts the
  reinforced estimate (19.13) on the core ("One travel time for the ends and the core");
* `concl2085_refl`: the conclusions of Proposition 20.8.5 for the reflected system;
* `prop2086A_of`: **Proposition 20.8.6** from Lemma 19.5.6 in the form `Lem1956fb`;
* `prop2086A : Prop2086A`, using `S1957.lem1956fb`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real Set MeasureTheory Filter Topology
open scoped Interval

lemma Eb_ge {h c x : ℝ} (hh : 0 < h) (hc : 1 ≤ c) (hx : 1 ≤ x) (hxc : x ≤ c) :
    1 + h * c ≤ Eb h c x := by
  rw [← Eb_self h c (by nlinarith)]; exact Eb_anti hh hc hx hxc

lemma Pf_eq_zarm {h ε : ℝ} (hh : 1 / 4 < h) (hε0 : 0 < ε) :
    Pf h ε = (1 - ε) / (2 * h) / (1 - (1 - ε) / (2 * h) / 2) * (1 + 0 / 2) := by
  have h1 : 2 * h ≠ 0 := by positivity
  have h2 : 4 * h - 1 + ε ≠ 0 := by linarith
  have h3 : 1 - (1 - ε) / (2 * h) / 2 ≠ 0 := by
    rw [div_div]
    have : (1 - ε) / (2 * h * 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have e1 : 1 - (1 - ε) / (2 * h) / 2 = (4 * h - 1 + ε) / (4 * h) := by
    field_simp; ring
  rw [Pf, e1]
  field_simp
  ring

lemma zarm_small {h s ε : ℝ} (N : NumHyp h s) (hε : s ^ 2 ≤ ε) : (1 - ε) / (2 * h) ≤ 2 / 3 := by
  have := N.h_pos
  rw [div_le_iff₀ (by positivity)]
  nlinarith [N.sh, N.h_lt]

namespace ArmSys

variable {θ : ℝ} {F G ra rb q : ℝ → ℝ} (S : ArmSys θ F G ra rb q)
include S

/-- `s⁶ e^{(h/s)θ} > 1`, from `θ > 3h` and `sinh a ≥ a` (so `sJ ≤ h` in (19.11)). -/
lemma exp_theta_gt : 1 < sin θ ^ 6 * exp (-cos θ / sin θ * θ) := by
  have N := S.num
  have hsp := S.s_pos
  have hs1 := N.s_lt_one
  have hh0 := N.h_pos
  have hhl := N.h_lt
  have hδ := NumHyp.h_le_delta (h := -cos θ) S.θ_gt rfl
  have hθ3 : 3 * -cos θ < θ := by linarith [pi_gt_three]
  set a := -log (sin θ) with ha
  have ha0 : 0 ≤ a := by rw [ha]; linarith [log_neg hsp hs1]
  have hsinh := Real.self_le_sinh_iff.2 ha0
  rw [Real.sinh_eq, ha, neg_neg, exp_log hsp, exp_neg, exp_log hsp] at hsinh
  -- `-2 log s ≤ h²/s`
  have hsh : sin θ ^ 2 + (-cos θ) ^ 2 = 1 := N.sh
  have h1 : -log (sin θ) * (2 * sin θ) ≤ (-cos θ) ^ 2 := by
    have : (sin θ)⁻¹ - sin θ = (-cos θ) ^ 2 / sin θ := by
      field_simp; linarith
    rw [this] at hsinh
    have := mul_le_mul_of_nonneg_right hsinh (by linarith : (0 : ℝ) ≤ 2 * sin θ)
    rw [show (-cos θ) ^ 2 / sin θ / 2 * (2 * sin θ) = (-cos θ) ^ 2 by field_simp] at this
    linarith
  have h2 : 0 < 6 * log (sin θ) + -cos θ / sin θ * θ := by
    have hk : -cos θ / sin θ * θ > -cos θ / sin θ * (3 * -cos θ) :=
      mul_lt_mul_of_pos_left hθ3 (div_pos hh0 hsp)
    have : -cos θ / sin θ * (3 * -cos θ) = 3 * (-cos θ) ^ 2 / sin θ := by ring
    rw [this] at hk
    have h3 : -log (sin θ) * 6 ≤ 3 * (-cos θ) ^ 2 / sin θ := by
      rw [le_div_iff₀ hsp]; linarith
    linarith
  have : sin θ ^ 6 * exp (-cos θ / sin θ * θ) = exp (6 * log (sin θ) + -cos θ / sin θ * θ) := by
    rw [exp_add, show (6 : ℝ) * log (sin θ) = ((6 : ℕ) : ℝ) * log (sin θ) by norm_num,
      ← log_pow, exp_log (by positivity)]
  rw [this]
  exact one_lt_exp_iff.2 h2

/-- **One travel time for the ends and the core** (proof of Proposition 20.8.6): an extra zero
at the left end, with remaining height `x` not larger than at the right end, is impossible. -/
theorem core_contra (hfb : Lem1956fb) {φ χ x : ℝ} (hC : Concl2085 θ F G φ χ) (hx1 : 1 < x)
    (hxc : x ≤ cbar θ) (hE : G φ * (G φ + 2) ≤ x * (x - 1))
    (hL : exp (-cos θ / sin θ * φ) ≤ Eb (-cos θ) (cbar θ) x)
    (hR : exp (-cos θ / sin θ * (θ - χ)) ≤ Eb (-cos θ) (cbar θ) x) : False := by
  obtain ⟨hφ0, hφ2, hχ2, hχθ, -, -, hFφ, -, -, hGχ, -, hFpos, hGpos, hcF, hcG⟩ := hC
  have N := S.num
  have hsp := S.s_pos
  have hs1 := N.s_lt_one
  have hh0 := N.h_pos
  set k := -cos θ / sin θ with hk
  have hk0 : 0 < k := div_pos hh0 hsp
  set c := cbar θ with hc
  have hc1 : 1 < c := by linarith
  have hcs : c = -cos θ / sin θ ^ 2 := rfl
  -- the reference time `J`
  set j := -2 * log (sin θ) / k with hj
  have hj0 : 0 < j := div_pos (by linarith [log_neg hsp hs1]) hk0
  have hkj : k * j = -2 * log (sin θ) := by rw [hj]; field_simp
  set ℓ := min (χ - φ) j with hℓ
  have hℓ0 : 0 ≤ ℓ := le_min (by linarith) hj0.le
  have hℓχ : φ + ℓ ≤ χ := by have := min_le_left (χ - φ) j; linarith
  set ε := exp (-(k * ℓ)) with hε
  have hε0 : 0 < ε := exp_pos _
  have hℓj : ℓ ≤ j := min_le_right _ _
  have hε1 : sin θ ^ 2 ≤ ε := by
    have h1 : -(k * j) ≤ -(k * ℓ) := by
      have := mul_le_mul_of_nonneg_left hℓj hk0.le; linarith
    have h2 : -(k * j) = 2 * log (sin θ) := by rw [hkj]; ring
    rw [h2] at h1
    have h3 : exp (2 * log (sin θ)) = sin θ ^ 2 := by
      rw [two_mul, exp_add, exp_log hsp]; ring
    rw [← h3, hε]; exact exp_le_exp.2 h1
  have hε1' : ε ≤ 1 := by
    rw [hε, exp_le_one_iff]
    have := mul_nonneg hk0.le hℓ0; linarith
  have hEb := Eb_ge hh0 hc1.le hx1.le hxc
  have hone : 1 + -cos θ * c = 1 / sin θ ^ 2 := N.one_add_hcb
  have hs2 : 0 < sin θ ^ 2 := by positivity
  have hsEb : 1 ≤ sin θ ^ 2 * Eb (-cos θ) c x := by
    rw [hone] at hEb
    have := mul_le_mul_of_nonneg_left hEb hs2.le
    rwa [mul_one_div_cancel hs2.ne'] at this
  have hbase : sin θ ^ 2 ≤ sin θ ^ 6 * Eb (-cos θ) c x ^ 2 := by
    have e : sin θ ^ 6 * Eb (-cos θ) c x ^ 2 = sin θ ^ 2 * (sin θ ^ 2 * Eb (-cos θ) c x) ^ 2 := by
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hsEb) hs2.le
    linarith
  have hEb0 : 0 ≤ Eb (-cos θ) c x := by
    have := mul_pos hh0 (by linarith : (0 : ℝ) < c); linarith
  have hε2 : ε ≤ sin θ ^ 6 * Eb (-cos θ) c x ^ 2 := by
    rcases min_choice (χ - φ) j with h | h
    · have hℓ' : ℓ = χ - φ := hℓ.trans h
      have hT : 1 < sin θ ^ 6 * exp (k * θ) := S.exp_theta_gt
      have e : ε * exp (k * θ) = exp (k * φ) * exp (k * (θ - χ)) := by
        rw [hε, ← exp_add, ← exp_add, hℓ']; congr 1; ring
      have h3 : ε * exp (k * θ) ≤ Eb (-cos θ) c x ^ 2 := by
        rw [e, sq]; exact mul_le_mul hL hR (exp_pos _).le hEb0
      calc ε ≤ ε * (sin θ ^ 6 * exp (k * θ)) := le_mul_of_one_le_right hε0.le hT.le
        _ = sin θ ^ 6 * (ε * exp (k * θ)) := by ring
        _ ≤ sin θ ^ 6 * Eb (-cos θ) c x ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
    · have hℓ' : ℓ = j := hℓ.trans h
      have : ε = sin θ ^ 2 := by
        rw [hε, hℓ', hkj, show -(-2 * log (sin θ)) = log (sin θ) + log (sin θ) by ring,
          exp_add, exp_log hsp]
        ring
      rw [this]; exact hbase
  -- Lemma 19.5.6 on the first `min(T, J)` units of the core
  have hsub : uIcc φ (φ + ℓ) ⊆ uIcc 0 θ := by
    rw [uIcc_of_le (by linarith), uIcc_of_le S.θ_pos.le]
    exact Icc_subset_Icc hφ0.le (by linarith)
  have hZ : Zarm (sin θ) (-cos θ) ℓ = (1 - ε) / (2 * -cos θ) := by
    rw [Zarm, hε, hk, neg_mul]
  have hZ1 : Zarm (sin θ) (-cos θ) ℓ ≤ 2 / 3 := by rw [hZ]; exact zarm_small N hε1
  have key := hfb F G φ ℓ (sin θ) (-cos θ) hsp hh0 hℓ0 (S.acF.mono hsub) (S.acG.mono hsub)
    (fun t ht => ⟨by
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h, hFφ]
        · exact (hFpos t ⟨h, by linarith [ht.2]⟩).le, by
        rcases eq_or_lt_of_le (ht.2.trans hℓχ) with h | h
        · rw [h, hGχ]
        · exact (hGpos t ⟨ht.1, h⟩).le⟩)
    (by filter_upwards [hcF] with t h1 ht using h1 ⟨ht.1, by linarith [ht.2]⟩)
    (by filter_upwards [hcG] with t h1 ht using h1 ⟨ht.1, by linarith [ht.2]⟩)
    hZ1 0 ⟨le_rfl, hℓ0⟩
  have hZ0 : Zarm (sin θ) (-cos θ) 0 = 0 := by simp [Zarm]
  rw [sub_zero, add_zero, hZ0, hZ] at key
  have hP : Pf (-cos θ) ε ≤ G φ := by
    rw [Pf_eq_zarm (by linarith [N.h_gt_of_cb hc1]) hε0]; exact key.1
  exact N.final_contra (x := x) (g := G φ) (ε := ε) hc1 hx1 hxc hE hε1 hε2 hP

/-- The conclusions of Proposition 20.8.5 for the reflected system. -/
lemma concl2085_refl {φ χ : ℝ} (hC : Concl2085 θ F G φ χ) :
    Concl2085 θ (fun t => G (θ - t)) (fun t => F (θ - t)) (θ - χ) (θ - φ) := by
  obtain ⟨φ'', χ'', hC''⟩ := prop2085A θ _ _ _ _ _ S.refl (lem2084A θ _ _ _ _ _ S.refl)
  obtain ⟨hφ0, -, -, hχθ, -, hneg, hFφ, -, hnegG, hGχ, -⟩ := hC
  have hC2 := hC''
  obtain ⟨a0, -, -, a3, -, aneg, aFφ, -, anegG, aGχ, -⟩ := hC2
  have e1 : φ'' = θ - χ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hnegG (θ - φ'') ⟨by linarith, by linarith⟩
      simp only at aFφ; linarith
    · have := aneg (θ - χ) ⟨by linarith, h⟩
      simp only [sub_sub_cancel] at this; linarith
  have e2 : χ'' = θ - φ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := anegG (θ - φ) ⟨h, by linarith⟩
      simp only [sub_sub_cancel] at this; linarith
    · have := hneg (θ - χ'') ⟨by linarith, by linarith⟩
      simp only at aGχ; linarith
  rw [e1, e2] at hC''
  exact hC''

end ArmSys

/-- **Proposition 20.8.6** (one zero per arm), from Lemma 19.5.6 in the form `Lem1956fb`. -/
theorem prop2086A_of (hfb : Lem1956fb) : Prop2086A := by
  intro θ F G ra rb q S φ χ hC
  have hC' := S.concl2085_refl hC
  have N := S.num
  have hh0 := N.h_pos
  have L := S.leftEnd hC
  have R := S.refl.leftEnd hC'
  obtain ⟨hφ0, hφ2, hχ2, hχθ, hmono, hneg, hFφ, hanti, hnegG, hGχ, hkin, hFpos, hGpos, -, -⟩ :=
    id hC
  have hpos : (∀ t ∈ Icc 0 φ, 0 < G t) ∧ (∀ t ∈ Icc 0 (θ - χ), 0 < F (θ - t)) := by
    have hEbc : ∀ y, 1 ≤ y → y ≤ cbar θ → 1 + -cos θ * cbar θ ≤ Eb (-cos θ) (cbar θ) y :=
      fun y hy1 hyc => Eb_ge hh0 (hy1.trans hyc) hy1 hyc
    have hθφ : θ - (θ - φ) = φ := by ring
    rcases L with ⟨hGL, hLL⟩ | ⟨xL, h1, h2, h3, h4⟩ <;>
      rcases R with ⟨hFR, hRR⟩ | ⟨xR, g1, g2, g3, g4⟩
    · exact ⟨hGL, hFR⟩
    · exfalso
      refine S.refl.core_contra hfb hC' g1 g2 g3 g4 ?_
      rw [hθφ]; exact hLL.trans (hEbc xR g1.le g2)
    · exfalso
      exact S.core_contra hfb hC h1 h2 h3 h4 (hRR.trans (hEbc xL h1.le h2))
    · exfalso
      rcases le_total xL xR with hxy | hxy
      · exact S.core_contra hfb hC h1 h2 h3 h4
          (g4.trans (Eb_anti hh0 (h1.le.trans h2) h1.le hxy))
      · refine S.refl.core_contra hfb hC' g1 g2 g3 g4 ?_
        rw [hθφ]; exact h4.trans (Eb_anti hh0 (g1.le.trans g2) g1.le hxy)
  obtain ⟨hGL, hFR'⟩ := hpos
  have hFR : ∀ t ∈ Icc χ θ, 0 < F t := by
    intro t ht
    have := hFR' (θ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using this
  -- the signs on `[0, θ]`
  have hFnn : ∀ t ∈ Icc 0 θ, φ ≤ t → 0 ≤ F t := by
    intro t ht h
    rcases eq_or_lt_of_le h with h' | h'
    · rw [← h', hFφ]
    · by_cases hc : t ≤ χ
      · exact (hFpos t ⟨h', hc⟩).le
      · exact (hFR t ⟨by linarith, ht.2⟩).le
  have hFp : ∀ t ∈ Icc 0 θ, φ < t → 0 < F t := by
    intro t ht h
    by_cases hc : t ≤ χ
    · exact hFpos t ⟨h, hc⟩
    · exact hFR t ⟨by linarith, ht.2⟩
  have hGp : ∀ t ∈ Icc 0 θ, t < χ → 0 < G t := by
    intro t ht h
    by_cases hc : t ≤ φ
    · exact hGL t ⟨ht.1, hc⟩
    · exact hGpos t ⟨by linarith, h⟩
  refine ⟨hφ0, hφ2, hχ2, hχθ, fun t ht => ⟨fun h => ?_, fun h => hneg t ⟨ht.1, h⟩⟩,
    fun t ht => ⟨fun h => ?_, fun h => by rw [h, hFφ]⟩,
    fun t ht => ⟨fun h => ?_, fun h => hnegG t ⟨h, ht.2⟩⟩,
    fun t ht => ⟨fun h => ?_, fun h => by rw [h, hGχ]⟩, fun t ht => ?_,
    fun t ht => (hGp t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])).le,
    fun t ht => (hFp t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])).le, ?_, ?_⟩
  · by_contra hc; push Not at hc; linarith [hFnn t ht hc]
  · rcases lt_trichotomy t φ with h' | h' | h'
    · linarith [hneg t ⟨ht.1, h'⟩]
    · exact h'
    · linarith [hFp t ht h']
  · by_contra hc; push Not at hc
    rcases eq_or_lt_of_le hc with h' | h'
    · rw [h', hGχ] at h; linarith
    · linarith [hGp t ht h']
  · rcases lt_trichotomy t χ with h' | h' | h'
    · linarith [hGp t ht h']
    · exact h'
    · linarith [hnegG t ⟨h', ht.2⟩]
  · rintro ⟨h1, h2⟩
    by_cases hc : t < φ
    · linarith [hGp t ht (by linarith)]
    · push Not at hc; linarith [hFnn t ht hc]
  · filter_upwards [S.lawA] with t h1 ht
    have htI : t ∈ Icc 0 θ := ⟨ht.1, by linarith [ht.2]⟩
    have hF : F t < 0 := hneg t ht
    have hG : 0 < G t := hGL t ⟨ht.1, ht.2.le⟩
    have := (h1 htI).1 hF
    rw [max_eq_right (by linarith)] at this
    exact le_antisymm this (S.ra_nn t)
  · filter_upwards [S.lawB] with t h1 ht
    have htI : t ∈ Icc 0 θ := ⟨by linarith [ht.1], ht.2⟩
    have hG : G t < 0 := hnegG t ht
    have hF : 0 < F t := hFR t ⟨ht.1.le, ht.2⟩
    have := (h1 htI).1 hG
    rw [max_eq_right (by linarith)] at this
    exact le_antisymm this (S.rb_nn t)

/-- **Proposition 20.8.6** (one zero per arm) for the abstract system of Section 20.8. -/
theorem prop2086A : Prop2086A := prop2086A_of S1957.lem1956fb

end AngledSofa.Obtuse.PatternI.P2086
