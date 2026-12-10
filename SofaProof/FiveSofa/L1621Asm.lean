import SofaProof.FiveSofa.L1621Defs
import SofaProof.FiveSofa.L1623Alg

/-!
# The fixed-length gain at the interface: the final comparison (proof of Lemma 16.3.1)

`gainAtInterface_of`: `L1631.GainAtInterface` follows from the open steps of `L1621Defs.lean`
(Lemma 16.2.1, the endpoint formula, (16.13), (16.22), (16.23) and (16.8)). This is the
paragraph "The two arms move apart" of the proof of Lemma 16.3.1.

* `gain_numeric`: the comparison itself, with `q = m_L/(s - a m_L)` and `t = (1 - a) q`:
  `m_L (w - a + (v - w)/4) + s((w² - u²)/2 - a w) > s E · y/(1 + y)` (and `> 0`).
* `sharp_one_sub_V`: `s(1 - V) ≤ m_L (1 - aV)`, i.e. `1 - V ≤ (1 - a) m_L/(s - a m_L)`
  (proof of Lemma 16.1.2).
* `gain_static`: the static data at an interface root.
-/

noncomputable section

namespace AngledSofa.FiveSofa.L1621

open Real Set Filter Topology AngledSofa.FivePhase AngledSofa.ObtuseFive AngledSofa.PivotNum
  AngledSofa.FiveSofa.L1631

local notation "E3" => ℝ × ℝ × ℝ
local notation "P" => ℝ × ℝ × ℝ × ℝ

/-- **The final comparison** (proof of Lemma 16.3.1, "The two arms move apart"). -/

theorem gain_numeric {s a L m u w vv E kl : ℝ} (hs : 0 < s) (hsa : s ^ 2 + a ^ 2 = 1)
    (ha0 : 0 ≤ a) (ha1 : a < 7 / 20) (hL0 : 0 < L) (hL1 : L ≤ 1) (hm0 : L / 3 ≤ m)
    (hm1 : m < 1 / 3) (hu0 : 0 < u) (hu : u ≤ kl / (1 + a)) (hkl : kl ≤ L * m / 2)
    (hw0 : 2 / 3 < w) (hw1 : w < 1) (hwV : s * (1 - w) ≤ m * (1 - a * w))
    (hv : vv - 1 ≤ (1 - a) * (L - m) / s) (hwv : w ≤ vv) (hE : 1 - a * w = (1 - a * u) * E) :
    0 < m * (w - a + (vv - w) / 4) + s * ((w ^ 2 - u ^ 2) / 2 - a * w) ∧
      s * E * ((vv - 1) / 2 / (1 + (vv - 1) / 2)) <
        m * (w - a + (vv - w) / 4) + s * ((w ^ 2 - u ^ 2) / 2 - a * w) := by
  have hs1 : s ≤ 1 := by nlinarith
  have hsg : 2 * (1 + a) / 3 < s := by
    by_contra hc
    push Not at hc
    have : s ^ 2 ≤ (2 * (1 + a) / 3) ^ 2 := pow_le_pow_left₀ hs.le hc 2
    nlinarith
  have hmpos : 0 < m := by linarith
  have hden : 0 < s - a * m := by nlinarith
  set q := m / (s - a * m) with hq
  set t := (1 - a) * q with ht
  clear_value q t
  have hq0 : 0 < q := by rw [hq]; exact div_pos hmpos hden
  have hmq : m = q * (s - a * m) := by rw [hq, div_mul_cancel₀ _ hden.ne']
  have hmsq : m ≤ s * q := by nlinarith [mul_nonneg hq0.le (mul_nonneg ha0 hmpos.le)]
  have hq1 : q * (2 + a) < 1 := by
    have h1 : m * (2 + 2 * a) < 1 / 3 * (2 + 2 * a) :=
      mul_lt_mul_of_pos_right hm1 (by linarith)
    have h2 : m * (2 + a) < s - a * m := by linarith
    rw [hq, div_mul_eq_mul_div, div_lt_one hden]; linarith
  have h1a : 0 < 1 - a := by linarith
  have ht2 : t * (2 + a) < 1 - a := by
    rw [ht, mul_assoc]; exact mul_lt_of_lt_one_right h1a hq1
  have ht1 : t < 1 - 2 * a := by
    have h2a : 2 * a * (1 + a) < 1 := by
      linarith [mul_le_mul_of_nonneg_left ha1.le ha0]
    by_contra hc; push Not at hc
    linarith [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ 2 + a)]
  have ht0 : 0 < t := by rw [ht]; exact mul_pos h1a hq0
  have hw : 1 - w ≤ t := by
    have h1 : (s - a * m) * (1 - w) ≤ (1 - a) * m := by linarith
    have e : (s - a * m) * t = (1 - a) * m := by
      calc (s - a * m) * t = (1 - a) * (q * (s - a * m)) := by rw [ht]; ring
        _ = (1 - a) * m := by rw [← hmq]
    have : (s - a * m) * (1 - w) ≤ (s - a * m) * t := by rw [e]; exact h1
    exact le_of_mul_le_mul_left this hden
  set y := (vv - 1) / 2 with hy
  clear_value y
  have hyt : y ≤ t := by
    have h0 : (1 - a) * (L - m) ≤ (1 - a) * (2 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) h1a.le
    have h1 : (1 - a) * (L - m) / s ≤ (1 - a) * (2 * m) / s :=
      div_le_div_of_nonneg_right h0 hs.le
    have h2 : (1 - a) * m / s ≤ t := by
      rw [div_le_iff₀ hs, ht]
      have := mul_le_mul_of_nonneg_left hmsq h1a.le
      linarith
    have e : (1 - a) * (2 * m) / s = 2 * ((1 - a) * m / s) := by ring
    rw [hy]; linarith
  have hy1 : 0 < 1 + y := by rw [hy]; linarith
  -- the factor `E`
  have hLm : L * m ≤ 1 * m := mul_le_mul_of_nonneg_right hL1 hmpos.le
  have hkl0 : kl < 1 / 6 := by linarith
  have hu6 : u < 1 / 6 := by
    rcases le_or_gt 0 kl with h | h
    · have := div_le_self h (by linarith : (1 : ℝ) ≤ 1 + a); linarith
    · have : kl / (1 + a) < 0 := div_neg_of_neg_of_pos h (by linarith)
      linarith
  have hau1 : a * u ≤ a * (1 / 6) := mul_le_mul_of_nonneg_left hu6.le ha0
  have hau : 0 < 1 - a * u := by linarith
  have hau0 : 0 ≤ a * u := mul_nonneg ha0 hu0.le
  have haw1 : a * w ≤ a * 1 := mul_le_mul_of_nonneg_left hw1.le ha0
  have hE0 : 0 < E := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hau.le hc
    linarith
  have hEge : 1 - a * w ≤ E := by
    have := mul_nonneg hau0 hE0.le
    have e : (1 - a * u) * E = E - a * u * E := by ring
    linarith
  have hE2 : 1 / 2 < E := by linarith
  have hwu0 : 0 ≤ a * (w - u) := mul_nonneg ha0 (by linarith)
  have h1E : a * (w - u) ≤ 1 - E := by
    have e : (1 - E) * (1 - a * u) = a * (w - u) := by linear_combination hE
    have h1E0 : 0 ≤ 1 - E := by
      by_contra hc; push Not at hc
      have := mul_neg_of_neg_of_pos hc hau
      linarith
    have := mul_nonneg h1E0 hau0
    have e2 : (1 - E) * (1 - a * u) = (1 - E) - (1 - E) * (a * u) := by ring
    linarith
  have hmE : q * (s * E) ≤ m := by
    have hms : m ≤ s * (w - u) := by
      have : 2 * m < s := by linarith
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ w - u by linarith) hs.le]
    have h1 : a * m ≤ s * (1 - E) := by
      have k1 := mul_le_mul_of_nonneg_left hms ha0
      have k2 := mul_le_mul_of_nonneg_left h1E hs.le
      linarith
    -- `q s E = m s E/(s - a m) ≤ m`
    have k3 : q * (s * E) * (s - a * m) = m * (s * E) := by
      calc q * (s * E) * (s - a * m) = (q * (s - a * m)) * (s * E) := by ring
        _ = m * (s * E) := by rw [← hmq]
    have k4 : m * (s * E) ≤ m * (s - a * m) := mul_le_mul_of_nonneg_left (by linarith) hmpos.le
    have k5 : q * (s * E) * (s - a * m) ≤ m * (s - a * m) := by linarith
    exact le_of_mul_le_mul_right k5 hden
  have hu2 : u ^ 2 ≤ q * t / 4 := by
    have h1 : u * (1 + a) ≤ L * m / 2 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + a)).mp hu; linarith
    have h2 : u * (1 + a) ≤ s * q / 2 := by linarith
    have h3 : (u * (1 + a)) ^ 2 ≤ (s * q / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    have h4 : s ^ 2 = (1 - a) * (1 + a) := by linear_combination hsa
    have e : (s * q / 2) ^ 2 = (1 - a) * (1 + a) * q ^ 2 / 4 := by rw [div_pow, mul_pow, h4]; ring
    rw [e] at h3
    have h5 : u ^ 2 * (1 + a) ≤ (1 - a) * q ^ 2 / 4 := by
      have : (u * (1 + a)) ^ 2 = (u ^ 2 * (1 + a)) * (1 + a) := by ring
      rw [this] at h3
      have : (1 - a) * (1 + a) * q ^ 2 / 4 = ((1 - a) * q ^ 2 / 4) * (1 + a) := by ring
      rw [this] at h3
      exact le_of_mul_le_mul_right h3 (by linarith)
    have h6 : u ^ 2 ≤ u ^ 2 * (1 + a) := by
      have := mul_nonneg (sq_nonneg u) ha0; linarith
    rw [ht]
    have : q * ((1 - a) * q) / 4 = (1 - a) * q ^ 2 / 4 := by ring
    linarith
  -- the chord
  set ch := w - a + (vv - w) / 4 with hch
  clear_value ch
  have hch0 : 0 ≤ ch := by rw [hch]; linarith
  set K := q * ch - q * t / 4 with hK
  clear_value K
  have hK1 : t - q * t + q * y / 2 ≤ K := by
    have h1 : 1 - t - a + y / 2 ≤ ch - t / 4 := by rw [hch, hy]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq0.le
    have e1 : q * (ch - t / 4) = K := by rw [hK]; ring
    have e2 : q * (1 - t - a + y / 2) = t - q * t + q * y / 2 := by rw [ht]; ring
    linarith
  have hK0 : 0 < K := by
    have h5 : 5 * t / 4 < 1 - a := by
      have := mul_le_mul_of_nonneg_left ha0 ht0.le
      linarith
    have h1 : 0 < ch - t / 4 := by rw [hch]; linarith
    have := mul_pos hq0 h1
    have e1 : q * (ch - t / 4) = K := by rw [hK]; ring
    linarith
  have hsE : 0 < s * E := by positivity
  have hmain : s * E * K < m * ch + s * ((w ^ 2 - u ^ 2) / 2 - a * w) := by
    have k1 : s * E * (q * ch) ≤ m * ch := by
      have := mul_le_mul_of_nonneg_right hmE hch0
      have e : s * E * (q * ch) = q * (s * E) * ch := by ring
      linarith
    have k2 : 0 ≤ s * (w * (w / 2 - a)) := mul_nonneg hs.le (mul_nonneg (by linarith) (by linarith))
    have k3 : s * u ^ 2 / 2 < s * E * u ^ 2 := by
      have hsu := mul_pos hs (pow_pos hu0 2)
      have := mul_lt_mul_of_pos_left hE2 hsu
      have e1 : s * u ^ 2 / 2 = s * u ^ 2 * (1 / 2) := by ring
      have e2 : s * E * u ^ 2 = s * u ^ 2 * E := by ring
      linarith
    have k4 : s * E * u ^ 2 ≤ s * E * (q * t / 4) := mul_le_mul_of_nonneg_left hu2 hsE.le
    have e : s * ((w ^ 2 - u ^ 2) / 2 - a * w) = s * (w * (w / 2 - a)) - s * u ^ 2 / 2 := by ring
    have e2 : s * E * K = s * E * (q * ch) - s * E * (q * t / 4) := by rw [hK]; ring
    linarith
  -- the comparison with `y/(1 + y)`
  have hcomp : y / (1 + y) ≤ t - q * t + q * y / 2 := by
    rw [div_le_iff₀ hy1]
    have hq12 : q < 1 / 2 := by
      have := mul_le_mul_of_nonneg_left ha0 hq0.le
      linarith
    rcases le_or_gt y 0 with h | h
    · have k1 : 0 ≤ t * (1 - q) * (1 + y) := by
        have := mul_pos ht0 (by linarith : (0 : ℝ) < 1 - q)
        exact mul_nonneg this.le hy1.le
      have k5 : 0 ≤ (-y) * (1 - q / 2) := mul_nonneg (by linarith) (by linarith)
      have k6 : 0 ≤ q * (y * y) := mul_nonneg hq0.le (mul_self_nonneg y)
      linarith
    · have ht1' : t < 1 := by linarith
      have k1 : (1 + y) * (1 + t) ≤ (1 + t) * (1 + t) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have k2 : (1 + t) * (1 + t) < 2 * 2 := mul_lt_mul'' (by linarith) (by linarith)
        (by linarith) (by linarith)
      have k3 : 0 ≤ (1 + y) * (1 + t) := by positivity
      have k4 : q / 2 * ((1 + y) * (1 + t)) ≤ 1 / 4 * ((1 + y) * (1 + t)) :=
        mul_le_mul_of_nonneg_right (by linarith) k3
      have hq2 : q / 2 * ((1 + y) * (1 + t)) ≤ 1 := by linarith
      have hqt : q * (1 + t) < 2 * t := by
        have := mul_lt_mul_of_pos_left ht1 hq0
        linarith
      have hd := mul_nonneg (sub_nonneg.2 hyt) (sub_nonneg.2 hq2)
      have hp : 0 ≤ (1 + y) * (t * (t - q * (1 + t) / 2)) :=
        mul_nonneg hy1.le (mul_nonneg ht0.le (by linarith))
      have e : (1 + t) * ((t - q * t + q * y / 2) * (1 + y) - y) =
          (t - y) * (1 - q / 2 * ((1 + y) * (1 + t))) +
            (1 + y) * (t * (t - q * (1 + t) / 2)) := by ring
      have hA : 0 ≤ (1 + t) * ((t - q * t + q * y / 2) * (1 + y) - y) := by
        rw [e]; exact add_nonneg hd hp
      have hA' : 0 ≤ (t - q * t + q * y / 2) * (1 + y) - y := by
        by_contra hc; push Not at hc
        have := mul_neg_of_pos_of_neg (by linarith only [ht0] : (0 : ℝ) < 1 + t) hc
        linarith only [this, hA]
      linarith only [hA']
  refine ⟨?_, ?_⟩
  · exact lt_trans (mul_pos hsE hK0) hmain
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hcomp.trans hK1) hsE.le) hmain

section Sharp

open AngledSofa.FiveSofa.Moments intervalIntegral

/-- **`s(1 - V) ≤ m_L (1 - aV)`** (proof of Lemma 16.1.2: `1 - V ≤ (1 - a) m_L/(s - a m_L)`). -/
theorem sharp_one_sub_V {a s L d u : ℝ} {X Y₁ Y₂ : ℝ → ℝ} (h : MomentSetup a s L d u X Y₁ Y₂) :
    s * (1 - pw d Y₁ Y₂ L) ≤ mL L * (1 - a * pw d Y₁ Y₂ L) := by
  have hs := h.s_pos
  have hsg := h.s_ge
  have hsl := h.s_le
  have ha0 := h.a_nonneg
  have hsa := h.sa
  have hPc := h.cont_pw
  have hW := continuous_WL L
  have hq0 : ∀ x ∈ Icc 0 L, 0 ≤ 1 - WL L x := fun x _ => by
    linarith [WL_le_one h.L_pos h.L_le_pi x]
  have h1 := h.first_comparison (q := fun x => 1 - WL L x) (by fun_prop)
    hq0 (ratioSq_one_sub_WL h.L_pos h.L_le_pi)
  have hZ := h.bridge_one_sub_WL
  rw [Zs] at hZ
  have hI : 0 ≤ ∫ x in (0 : ℝ)..d, (1 - WL L x) := intervalIntegral.integral_nonneg h.d_nonneg
    fun x hx => hq0 x ⟨hx.1, hx.2.trans h.d_le⟩
  have hd := mul_nonpos_of_nonpos_of_nonneg h.dterm_nonpos hI
  set V := pw d Y₁ Y₂ L
  have h2 : ∫ x in (0 : ℝ)..L, (1 - WL L x) * (1 - a * pw d Y₁ Y₂ x) ≤
      ∫ x in (0 : ℝ)..L, (1 - WL L x) * (1 - a * V) :=
    intervalIntegral.integral_mono_on h.L_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx =>
        mul_le_mul_of_nonneg_left (by nlinarith [h.V_le hx]) (hq0 x hx)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_WL h.L_pos h.L_le_pi] at h2
  nlinarith

end Sharp

theorem contDiffOn_VP : ContDiffOn ℝ 1 VP SP := by
  unfold VP
  exact ((cd_gII isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)).sub (cd_tan_half cdP1 SP_W)).div
    (cd_sin cdP1) fun p hp => (sin_pos_W (SP_W p hp)).ne'

theorem contDiffOn_UP : ContDiffOn ℝ 1 UP SP := by
  unfold UP
  exact ((cd_fMid isOpen_SP cdP1 SP_W cdP2 cdP4 (cdP1.sub cdP3)).sub (cd_tan_half cdP1 SP_W)).div
    (cd_sin cdP1) fun p hp => (sin_pos_W (SP_W p hp)).ne'

theorem gapD_eq_VP_sub_UP : gapD = fun p => VP p - UP p := by
  funext p
  simp only [gapD, VP, UP]
  rw [← sub_div]
  ring_nf

/-- **The static data at an interface root**: the two arms meet (`U = V`), the bounds of
Lemma 16.1.2, and the final comparison `gain_numeric`. -/
theorem gain_static (h6 : KLmL1608) {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) {φ ψ lam : ℝ}
    (hr : ObtuseTypeRoot θ φ ψ lam) (he : ψ = θ / 2) :
    UP (θ, (φ, ψ, lam)) = VP (θ, (φ, ψ, lam)) ∧
      UP (θ, (φ, ψ, lam)) =
        (fw θ (uP (θ, (φ, ψ, lam))) (θ - ψ - φ) - tan (θ / 2)) / sin θ ∧
      0 ≤ uP (θ, (φ, ψ, lam)) ∧ uP (θ, (φ, ψ, lam)) ≤ 1 ∧ 0 ≤ θ - ψ - φ ∧ θ - ψ - φ ≤ 1 ∧
      0 < Moments.mL (θ - ψ - φ) * (VP (θ, (φ, ψ, lam)) - -cos θ +
          (vP (θ, (φ, ψ, lam)) - VP (θ, (φ, ψ, lam))) / 4) +
        sin θ * ((VP (θ, (φ, ψ, lam)) ^ 2 - uP (θ, (φ, ψ, lam)) ^ 2) / 2 -
          -cos θ * VP (θ, (φ, ψ, lam))) ∧
      sin θ * exp (cos θ / sin θ * (θ - ψ - φ)) *
          ((vP (θ, (φ, ψ, lam)) - 1) / 2 / (1 + (vP (θ, (φ, ψ, lam)) - 1) / 2)) <
        Moments.mL (θ - ψ - φ) * (VP (θ, (φ, ψ, lam)) - -cos θ +
          (vP (θ, (φ, ψ, lam)) - VP (θ, (φ, ψ, lam))) / 4) +
        sin θ * ((VP (θ, (φ, ψ, lam)) ^ 2 - uP (θ, (φ, ψ, lam)) ^ 2) / 2 -
          -cos θ * VP (θ, (φ, ψ, lam))) := by
  have hW := Ico_sub_W hθ
  obtain ⟨hs, ht0, ht1, hs2⟩ := trig_bounds_Ico hθ
  have hsne : sin θ ≠ 0 := hs.ne'
  have hθ2 : θ < 2 := hθ.2.trans FiveSofa.θ₂_lt_two
  have hcos0 : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_gt_three])
  have ha1 : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  have hc' := hr
  obtain ⟨hφ0, hψ1, hψ2, hmatch⟩ := hc'
  set L := θ - ψ - φ with hLdef
  have hL0 : 0 < L := by rw [hLdef]; linarith
  have hL1 : L ≤ 1 := by rw [hLdef]; linarith
  set ξ := θ / 2 - φ - L with hξdef
  have hξ0 : ξ = 0 := by rw [hξdef, hLdef, he]; ring
  set u := uOf θ φ lam with hu
  set v := vOf θ φ lam with hv
  have huP : uP (θ, (φ, ψ, lam)) = u := rfl
  have hvP : vP (θ, (φ, ψ, lam)) = v := rfl
  set f := fw θ u L with hf
  set g := gw θ u v L with hg
  set τ := tan (θ / 2) with hτdef
  have e1 : θ - ψ = φ + L := by rw [hLdef]; ring
  have hUP : UP (θ, (φ, ψ, lam)) = (f - τ) / sin θ := by
    simp only [UP]; rw [e1, fMid_shift hsne]
  have hVP : VP (θ, (φ, ψ, lam)) = (g - τ) / sin θ := by
    simp only [VP]; rw [e1, gII_shift hsne]
  -- the root data
  obtain ⟨hM, -⟩ := FiveSofa.momentSetup_obtuse hθ hr
  have hYL : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) L =
      (g - τ) / sin θ := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le le_rfl]
    simp only [FiveSofa.Y₁a, gII_shift hsne]; rfl
  have hY0 : FiveSofa.Moments.pw L (FiveSofa.Y₁a θ φ lam) (FiveSofa.Y₂o θ φ ψ lam) 0 = v := by
    rw [FiveSofa.Moments.MomentSetup.pw_of_le hL0.le]
    simp only [FiveSofa.Y₁a, add_zero]
    have e0 := gII_shift hsne φ lam 0
    rw [add_zero] at e0
    rw [e0]
    rw [show gw θ u v 0 = tan (θ / 2) + sin θ * v from linODE_self _ _ _ _]
    field_simp; ring
  have hY10 : FiveSofa.Y₁a θ φ lam 0 = v := by
    rw [← hY0, FiveSofa.Moments.MomentSetup.pw_of_le hL0.le]
  have hV1 : (g - τ) / sin θ < 1 := hYL ▸ hM.V_lt_one
  have hV0 : 2 / 3 < (g - τ) / sin θ := hYL ▸ hM.V_gt
  have hu0 : 0 < u := hM.u_pos
  have hule : u ≤ Moments.kL L / (1 + -cos θ) := hM.u_le
  have hvle : v - 1 ≤ (1 - -cos θ) * (L - Moments.mL L) / sin θ := hY10 ▸ hM.v_le
  have hwv : (g - τ) / sin θ ≤ v := by
    have := hM.V_le (x := 0) ⟨le_rfl, hL0.le⟩
    rw [hYL, hY0] at this; exact this
  have hsharp := sharp_one_sub_V hM
  rw [hYL] at hsharp
  have hLle : L ≤ 0.966 := hM.L_le
  -- the junction: `f = g`
  have hroot : (f - g) * sin θ * C₀ θ ξ +
      S₁ θ ξ * ((cos θ + 1 / 2) * (f + g) + τ - sin θ) = 0 := by
    have e2 : ψ - θ / 2 = ξ := by rw [hξdef, hLdef]; ring
    have h := hmatch.1
    rw [e1, e2, fMid_shift hsne, gII_shift hsne] at h
    exact h
  rw [hξ0, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero] at hroot
  have hfg : f = g := by
    have := (mul_eq_zero.mp hroot).resolve_right hsne
    linarith
  have hEeq : 1 - -cos θ * ((g - τ) / sin θ) = (1 - -cos θ * u) * exp (cos θ / sin θ * L) := by
    have := L1623.one_add_cos_fw hsne u L
    rw [← hf, ← hfg] at *
    linear_combination this
  have hu6 : u < 1 / 6 := hM.u_lt
  have hLπ : L ≤ π := by linarith [pi_gt_three]
  have key := gain_numeric hs (by linarith) (by linarith) ha1 hL0 hL1
    (FiveSofa.Moments.third_le_mL hL0 hLπ) (FiveSofa.Moments.mL_lt hL0 hLle) hu0 hule
    (h6 L hL0 hLle) hV0 hV1 hsharp hvle hwv hEeq
  rw [hUP, hVP, huP, hvP, hfg]
  exact ⟨rfl, by rw [← hfg], hu0.le, by linarith, hL0.le, hL1, key⟩

/-- **The fixed-length gain at the interface** (first inequality of (16.21)), from the open
steps of `L1621Defs.lean`. -/
theorem gainAtInterface_of (h1 : Lem1621) (h2 : EndpointFormula1621) (h3 : Cheb1613)
    (h4 : Chord1622) (h5 : Phase1623) (h6 : KLmL1608) : GainAtInterface := by
  intro θ hθ c hr he v hv1 hvL hmI hmR
  have hd : GainDir θ c v := ⟨hθ, hr, he, hv1, hvL, hmI, hmR⟩
  obtain ⟨hp, -, -⟩ := h1 θ c v hd
  have hEF := h2 θ c v hd
  have hCh := h4 θ c v hd
  have hPh := h5 θ c v hd
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at hr he hEF hCh hPh
  obtain ⟨hUV, hUf, hu0, hu1, hL0, hL1, hpos, hlt⟩ := gain_static h6 hθ hr he
  have hCb := h3 θ hθ _ _ hu0 hu1 hL0 hL1
  rw [← hUf] at hCb
  have hW := Ico_sub_W hθ
  have hs := sin_pos_W hW
  set p0 : P := (θ, (φ, ψ, lam)) with hp0
  -- the derivative of the gap
  have hdV : DifferentiableAt ℝ VP p0 := diffAt_of_SP (p0 := p0) contDiffOn_VP hW
  have hdU : DifferentiableAt ℝ UP p0 := diffAt_of_SP (p0 := p0) contDiffOn_UP hW
  have hD : fderiv ℝ gapD p0 v = fderiv ℝ VP p0 v - fderiv ℝ UP p0 v := by
    have := (hdV.hasFDerivAt.sub hdU.hasFDerivAt).fderiv
    rw [gapD_eq_VP_sub_UP, show (fun p => VP p - UP p) = VP - UP from rfl, this]; rfl
  rw [hD]
  set dP := fderiv ℝ pP p0 v
  set dU := fderiv ℝ UP p0 v
  set dV := fderiv ℝ VP p0 v
  set r := rE p0 with hr
  set E := exp (cos θ / sin θ * (θ - ψ - φ)) with hE
  have hrE : r = E / sin θ := rfl
  set w := VP p0
  set u := uP p0
  set vv := vP p0
  set m := Moments.mL (θ - ψ - φ)
  set Y := (vv - 1) / 2 / (1 + (vv - 1) / 2) with hY
  rw [hUV] at hEF hCb
  -- `s² G ≥ m (…) + s(…)` with `G = dV - dU + r dP`
  have k1 : (w ^ 2 - u ^ 2) / 2 - -cos θ * w ≤ sin θ * (r * dP - dU) := by
    rw [hEF]; linarith
  have k2 := mul_le_mul_of_nonneg_left k1 hs.le
  have hG : m * (w - -cos θ + (vv - w) / 4) + sin θ * ((w ^ 2 - u ^ 2) / 2 - -cos θ * w) ≤
      sin θ ^ 2 * (dV - dU + r * dP) := by
    have e : sin θ ^ 2 * (dV - dU + r * dP) = sin θ ^ 2 * dV + sin θ * (sin θ * (r * dP - dU)) := by
      ring
    rw [e]
    have : m * (w - -cos θ + (vv - w) / 4) = m * (w + cos θ + (vv - w) / 4) := by ring
    linarith
  have hs2 : 0 < sin θ ^ 2 := by positivity
  have hG0 : 0 < dV - dU + r * dP := by
    have := lt_of_lt_of_le hpos hG
    exact pos_of_mul_pos_right this hs2.le
  have hGY : r * Y < dV - dU + r * dP := by
    have h := lt_of_lt_of_le hlt hG
    have e : sin θ * E * Y = sin θ ^ 2 * (r * Y) := by rw [hrE]; field_simp
    rw [e] at h
    exact lt_of_mul_lt_mul_left h hs2.le
  have hr0 : 0 < r := by rw [hrE]; exact div_pos (exp_pos _) hs
  have hrP : r * dP < 0 := mul_neg_of_pos_of_neg hr0 hp
  rcases le_or_gt (1 - 2 * v.2.1) 0 with hm | hm
  · rw [max_eq_left hm, mul_zero]; linarith
  · rw [max_eq_right hm.le]
    have : r * (1 - 2 * v.2.1 + dP) ≤ r * Y := mul_le_mul_of_nonneg_left hPh hr0.le
    nlinarith

end AngledSofa.FiveSofa.L1621
