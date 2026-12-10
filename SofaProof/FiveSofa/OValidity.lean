import SofaProof.FiveSofa.OInstance
import SofaProof.ObtuseFive.SharpTheta2
import SofaProof.AcuteMono.ClosedForms

/-!
# Theorem 13.6.3(e) from the bounds (16.1.2) of Lemma 16.1.2

This is the proof of Theorem 13.6.3(e) in Section 16.5 ("Validity, the swept niche and the
areas").  It derives the conditions `FiveConditions` of Theorem 13.5.4, (P0)–(P4) together with
`u < 1/6`, from the bounds (16.1.2) of Lemma 16.1.2 at a root.  Those bounds are collected in
the named statement `FiveBounds`, and `LamBounds` (Theorem 13.6.3(a)) is one of them.

Notation: `f` is the arm, `F = (f - τ)/s`, `G(t) = F(θ - t)`, `𝖺 = -cos θ`, `𝗸 = 𝖺/s`,
`u = F(φ)`, `v = G(φ)`, `V = F(ψ) = G(θ - ψ)`.  On phase II the arm solves `F' = (1 - 𝖺F)/s`,
so `F(t) = 1/𝖺 - e^{-𝗸(t-φ)} (1/𝖺 - u)` (`Fa_phaseII`).  The bound `𝖺 < 7/20` on `[π/2, θ₂]`
is `ThreePhaseMatch.neg_cos_lt_of_le_θ₂` (from `θ₂ < arccos (-7/20)`, `SharpTheta2.lean`).

* (P0): for the obtuse order `L ≤ θ/2 - φ`; for the Gerver order, `L ≤ H_max = θ₂/2`.
* (P1): `X' > 0` from `u < 1/𝖺`; `Y' < 0` and reflection; and on an obtuse middle piece
  Lemma 13.4.2 ("middle reflection"), here the field `FiveBounds.middle`.
* (P2): `F(ψ) = V > 2/3`.  For `F(θ/2) < 1`: in the obtuse order it follows from (P1) and
  `V < 1`.  In the Gerver order `θ/2 - φ < 5/6` and `u < 1/6`, by the explicit phase-II solution
  (the paper argues by concavity).
* (P3): `G(0) = λ - 1/s² > 5/6`, so `s min (G(0), v) > 2/3 > v - 1`.
* (P4): `s λ sin φ = s² u + (1 - cos φ)/2 + 𝖺 ≥ 𝖺` gives `sin φ ≥ 𝗸/λ > 4𝗸/11 ≥ 4η/11`, with
  `η = θ - π/2`.  Then `v (η - φ)₊² < (5/3)(7η/11)² < 4η/11` because `η < π/6`.  This is the
  paper's width comparison with `C = 5/3`.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive

/-- **Lemma 16.1.2 at a five-phase root**: the bounds (16.1.2) that Section 16.5 uses, for the
arm `f = obtuseFivePhaseArm θ φ ψ λ`, `F = (f - τ)/s`, `G(t) = F(θ - t)`:

* `u = F(φ) < 1/6`, `v = G(φ) < 5/3`, `2/3 < V = F(ψ)`, `2 ≤ λ < 11/4`;
* `Y' < 0`: `G` decreases strictly on `[φ, θ - ψ]`;
* in the Gerver order (`ψ < θ/2`): the root satisfies the hypothesis
  `L = θ - ψ - φ ≤ H_max = θ₂/2` of Lemma 16.1.2;
* in the obtuse order (`θ/2 ≤ ψ`): `F` increases strictly on the middle piece `[θ - ψ, ψ]`.
  Section 16.5 deduces this from Lemma 13.4.2 ("middle reflection") with `0 < U < V < 1`.

The remaining bounds of (16.1.2), `V < 1` and `H_* - Φ < 5/6` in the Gerver order, are derived
in `fiveConditions_of_bounds` (`OSetup.Ga_T_lt_one`, `eta_bound`).

The bound `𝖺 < 1/√8` of (16.1.1), which Lemma 16.1.2 uses, is proved
(`ThreePhaseMatch.neg_cos_lt_of_le_θ₂`). -/
structure FiveBounds (θ φ ψ lam : ℝ) : Prop where
  u_lt : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < 1 / 6
  v_lt : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ < 5 / 3
  V_gt : 2 / 3 < Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ
  lam_ge : 2 ≤ lam
  lam_lt : lam < 11 / 4
  Y_anti : StrictAntiOn (Ga θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - ψ))
  L_le : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2
  middle : θ / 2 ≤ ψ → StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc (θ - ψ) ψ)

/-- **Lemma 16.1.2** (the bounds (16.1.2)) at every five-phase root on `[π/2, θ₂)`. -/
def FiveBoundsAll : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, obtuseTriple θ c → FiveBounds θ c.1 c.2.1 c.2.2

/-- **Theorem 13.6.3(a)** (`2 ≤ λ < 11/4`) from Lemma 16.1.2. -/
theorem lamBounds_of (h : FiveBoundsAll) : LamBounds := fun θ hθ c hc =>
  ⟨(h θ hθ c hc).lam_ge, (h θ hθ c hc).lam_lt⟩

/-! ### Phase II -/

section PhaseII

variable {θ φ ψ lam : ℝ}

/-- At a root, the arm is `fMid` on `[φ, θ - ψ]`. -/
theorem arm_phaseII (hc : obtuseTriple θ (φ, ψ, lam)) {t : ℝ} (ht : t ∈ Icc φ (θ - ψ)) :
    obtuseFivePhaseArm θ φ ψ lam t = fMid θ φ lam t := by
  rcases eq_or_lt_of_le ht.1 with e | e
  · subst e
    have hφ : 0 ≤ φ := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.le
    rw [(phaseI_of_root hc).1 φ ⟨hφ, le_rfl⟩]
    unfold fMid
    rw [linODE_self]
  · rcases hc with ⟨-, -, hψ, -⟩ | ⟨-, h1, -⟩
    · simp only [obtuseFivePhaseArm, if_pos hψ]
      exact fivePhaseArm_of_mid e ht.2
    · simp only at h1
      simp only [obtuseFivePhaseArm, if_neg (not_lt.mpr h1)]
      exact obtuseTypeArm_II e ht.2

/-- **The phase-II solution**: `F(t) = -1/c + e^{k (t - φ)} (u + 1/c)`, `k = c/s`. -/
theorem Fa_phaseII (h0 : π / 2 < θ) (hπ : θ < π) (hc : obtuseTriple θ (φ, ψ, lam)) {t : ℝ}
    (ht : t ∈ Icc φ (θ - ψ)) :
    Fa θ (obtuseFivePhaseArm θ φ ψ lam) t = -1 / cos θ +
      exp (cos θ / sin θ * (t - φ)) * (Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ + 1 / cos θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hφφ : φ ∈ Icc φ (θ - ψ) := ⟨le_rfl, ht.1.trans ht.2⟩
  simp only [Fa]
  rw [arm_phaseII hc ht, arm_phaseII hc hφφ, fMid_sub_tan_half hs.ne', AcuteMono.F0_eq_F0e hs.ne' hcos.ne]
  have e0 : fMid θ φ lam φ = fI θ lam φ := by unfold fMid; rw [linODE_self]
  rw [e0]
  unfold AcuteMono.F0e AcuteMono.kk
  field_simp
  ring

/-- **`X' > 0`**: `F` increases strictly on `[φ, θ - ψ]` when `u < 1/𝖺`. -/
theorem Fa_strictMonoOn_II (h0 : π / 2 < θ) (hπ : θ < π) (hc : obtuseTriple θ (φ, ψ, lam))
    (hu : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < -1 / cos θ) :
    StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - ψ)) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have hk : cos θ / sin θ < 0 := div_neg_of_neg_of_pos hcos hs
  intro x hx y hy hxy
  rw [Fa_phaseII h0 hπ hc hx, Fa_phaseII h0 hπ hc hy]
  have hneg : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ + 1 / cos θ < 0 := by
    have : -1 / cos θ = -(1 / cos θ) := by ring
    linarith
  have : exp (cos θ / sin θ * (y - φ)) < exp (cos θ / sin θ * (x - φ)) :=
    exp_lt_exp.mpr (by nlinarith)
  nlinarith

end PhaseII

/-! ### Numerical lemmas -/

/-- `e^{-y} ≥ 1 - y + y²/2 - 2y³/9` for `0 ≤ y ≤ 1`. -/
theorem exp_neg_ge {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    1 - y + y ^ 2 / 2 - 2 / 9 * y ^ 3 ≤ exp (-y) := by
  have h := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
    (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  rw [abs_neg, abs_of_nonneg h0] at h
  have := (abs_le.1 h).1
  norm_num at this
  nlinarith

/-- The Gerver-order bound `F(θ/2) < 1`: with `x < 5/6` and `u < 1/6`, the phase-II solution
started at `u` stays below one. -/
theorem phaseII_lt_one {a s x u : ℝ} (ha0 : 0 < a) (ha : a < 7 / 20) (hs0 : 0 < s)
    (hsa : s ^ 2 + a ^ 2 = 1) (hx0 : 0 ≤ x) (hx : x < 5 / 6) (hu : u < 1 / 6) :
    1 / a - exp (-(a / s) * x) * (1 / a - u) < 1 := by
  -- `𝗸 ≤ a (1 + 0.6 a²)`
  have hsk : 1 ≤ s * (1 + 0.6 * a ^ 2) := by
    have h1 : 1 ≤ (s * (1 + 0.6 * a ^ 2)) ^ 2 := by
      have : (s * (1 + 0.6 * a ^ 2)) ^ 2 = (1 - a ^ 2) * (1 + 0.6 * a ^ 2) ^ 2 := by
        rw [mul_pow, show s ^ 2 = 1 - a ^ 2 by linarith]
      rw [this]
      have ha2 : a ^ 2 < 0.1225 := by nlinarith
      nlinarith [sq_nonneg a, pow_pos ha0 4, pow_pos ha0 6]
    have : 0 ≤ s * (1 + 0.6 * a ^ 2) := by positivity
    nlinarith [sq_nonneg (s * (1 + 0.6 * a ^ 2) - 1)]
  set y := 5 / 6 * (a * (1 + 0.6 * a ^ 2)) with hy
  have hk : a / s ≤ a * (1 + 0.6 * a ^ 2) := by
    rw [div_le_iff₀ hs0]; nlinarith
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by rw [hy]; nlinarith
  have hE : exp (-y) ≤ exp (-(a / s) * x) := by
    apply exp_le_exp.mpr
    have : a / s * x ≤ a * (1 + 0.6 * a ^ 2) * (5 / 6) :=
      mul_le_mul hk hx.le hx0 (by positivity)
    linarith
  have hP := exp_neg_ge hy0 hy1
  -- the polynomial inequality `P(y) (1 - a/6) ≥ 1 - a`
  have hpoly : 1 - a ≤ (1 - y + y ^ 2 / 2 - 2 / 9 * y ^ 3) * (1 - a / 6) := by
    rw [hy]
    have h2 : 0 < a ^ 2 := by positivity
    have : 0 ≤ a ^ 2 * (35 / 72 - 2669 / 3888 * a - 65 / 216 * a ^ 3 - 23 / 144 * a ^ 5 -
      1 / 36 * a ^ 7) := by
      apply mul_nonneg h2.le
      have : a ^ 3 ≤ 0.05 := by nlinarith
      have : a ^ 5 ≤ 0.01 := by nlinarith [pow_pos ha0 3]
      have : a ^ 7 ≤ 0.01 := by nlinarith [pow_pos ha0 5]
      nlinarith
    nlinarith [pow_pos ha0 4, pow_pos ha0 6, pow_pos ha0 8]
  have hEpos : 0 < exp (-(a / s) * x) := exp_pos _
  have h1a : 0 < 1 / a - u := by
    have : 2 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith
    linarith
  -- `E (1/a - u) > 1/a - 1`
  have key : 1 / a - 1 < exp (-(a / s) * x) * (1 / a - u) := by
    have h1 : (1 - a) / a ≤ exp (-(a / s) * x) * (1 - a / 6) / a := by
      apply div_le_div_of_nonneg_right _ ha0.le
      nlinarith
    have h2 : exp (-(a / s) * x) * (1 - a / 6) / a < exp (-(a / s) * x) * (1 / a - u) := by
      rw [mul_div_assoc]
      apply mul_lt_mul_of_pos_left _ hEpos
      rw [sub_div]
      have : a / 6 / a = 1 / 6 := by field_simp
      rw [this]
      linarith
    have : (1 - a) / a = 1 / a - 1 := by field_simp
    linarith
  linarith

/-- The bound behind `H_* - Φ < 5/6`: with `η = θ - π/2`, `𝗸 = tan η` and `sin η < 7/20`,
`η/2 - 0.0479 ≤ 4𝗸/11`. -/
theorem eta_bound {η k : ℝ} (hη0 : 0 < η) (hη1 : η < π / 6) (ha : sin η < 7 / 20)
    (hk : k * cos η = sin η) : η / 2 - 0.0479 ≤ 4 / 11 * k := by
  have hsl : η - η ^ 3 / 6 ≤ sin η := sin_ge_sub_cube hη0.le
  have hπ := pi_lt_d2
  have hη2 : η < 0.358 := by
    by_contra hn
    push Not at hn
    have h1 : η < 0.53 := by linarith
    have : 0 ≤ (η - 0.358) * (1 - (η ^ 2 + 0.358 * η + 0.358 ^ 2) / 6) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hcb := (abs_le.1 (cos_bound (x := η) (by rw [abs_of_pos hη0]; linarith))).2
  rw [abs_of_pos hη0] at hcb
  have hC0 : 0 < 1 - η ^ 2 / 2 + η ^ 4 * (5 / 96) := by nlinarith
  have hcpos : 0 < cos η := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hk0 : 0 ≤ k := by
    by_contra hn
    push Not at hn
    have := mul_neg_of_neg_of_pos hn hcpos
    linarith [sin_pos_of_pos_of_lt_pi hη0 (by linarith)]
  have h1 : η - η ^ 3 / 6 ≤ k * (1 - η ^ 2 / 2 + η ^ 4 * (5 / 96)) := by
    have : k * cos η ≤ k * (1 - η ^ 2 / 2 + η ^ 4 * (5 / 96)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    linarith
  have h2 : (η / 2 - 0.0479) * (1 - η ^ 2 / 2 + η ^ 4 * (5 / 96)) ≤
      4 / 11 * (η - η ^ 3 / 6) := by
    have hd : 0 < 0.358 - η := by linarith
    nlinarith [mul_pos hd hη0, mul_pos hd (pow_pos hη0 2), mul_pos hd (pow_pos hη0 3),
      mul_pos hd (pow_pos hη0 4), pow_pos hη0 3, pow_pos hη0 4, pow_pos hη0 5]
  have : (η / 2 - 0.0479) * (1 - η ^ 2 / 2 + η ^ 4 * (5 / 96)) ≤
      4 / 11 * k * (1 - η ^ 2 / 2 + η ^ 4 * (5 / 96)) := by nlinarith
  exact le_of_mul_le_mul_right this hC0

/-- The numerical step of (P3): `v - 1 < s min (G(0), v)`. -/
theorem P3_aux {s G0 v : ℝ} (hs1 : 0.93 < s) (hs1' : s ≤ 1) (hG0 : 5 / 6 < G0) (hv : v < 5 / 3) :
    v - 1 < s * min G0 v := by
  rcases le_total G0 v with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]
    rcases le_total 0 v with h' | h'
    · nlinarith
    · nlinarith

/-! ### Section 16.5: the conditions of Theorem 13.5.4 -/

section Derive

variable {θ φ ψ lam : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
  (hB : FiveBounds θ φ ψ lam)
include hθ hc hB

/-- **Proof of Theorem 13.6.3(e)** (Section 16.5): at a root, the bounds (16.1.2) give the
conditions (P0)–(P4) of Theorem 13.5.4. -/
theorem fiveConditions_of_bounds : FiveConditions θ φ ψ lam := by
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have h0 := hθ.1
  have hθ₁ : θ < 2 * π / 3 := lt_two_pi_div_three hθ
  have hθ₂' := θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  have ha : -cos θ < 7 / 20 := ThreePhaseMatch.neg_cos_lt_of_le_θ₂ h0.le hθ.2.le
  have hsc := sin_sq_add_cos_sq θ
  obtain ⟨hφ0, hφψ, hψθ, hφm⟩ : 0 < φ ∧ φ < ψ ∧ ψ < θ - φ ∧ φ < θ / 2 := by
    rcases hc with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
    · exact ⟨h1, h2, by linarith, by linarith⟩
    · simp only at h1 h2 h3
      exact ⟨h1, by linarith, h3, by linarith⟩
  -- `X' > 0` and the reflection of `Y' < 0`
  have hX := Fa_strictMonoOn_II h0 hπ hc (by
    have : 2 < -1 / cos θ := by
      rw [lt_div_iff_of_neg hcos]; linarith
    linarith [hB.u_lt])
  have hY : StrictMonoOn (Fa θ f) (Icc ψ (θ - φ)) := fun x hx y hy hxy => by
    have := hB.Y_anti ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith : θ - y < θ - x)
    simpa only [Ga_eq, sub_sub_cancel] using this
  have P1 : StrictMonoOn (Fa θ f) (Icc φ (θ - φ)) := by
    rcases lt_or_ge ψ (θ / 2) with hψ | hψ
    · exact StrictMonoOn.Icc_glue (hX.mono (Icc_subset_Icc le_rfl (by linarith))) hY hφψ.le
        hψθ.le
    · exact StrictMonoOn.Icc_glue (StrictMonoOn.Icc_glue hX (hB.middle hψ) (by linarith)
        (by linarith)) hY (by linarith) hψθ.le
  -- the phase-I constant: `s λ sin φ = s² u + (1 - cos φ)/2 - c`
  have hτ : tan (θ / 2) * sin θ = 1 - cos θ := tau_eq hs.ne'
  have hfφ : f φ = fI θ lam φ := (phaseI_of_root hc).1 φ ⟨hφ0.le, le_rfl⟩
  have hu0 : 0 < Fa θ f φ := by
    rw [Fa, hfφ]
    have : tan (θ / 2) < fI θ lam φ := by
      rcases hc with hG' | hO
      · exact (gerver_signs h0.le hθ₁ hG').1
      · exact (obtuse_signs_bounds h0.le hθ₁ hO).1
    exact div_pos (by linarith) hs
  have hlamsin : sin θ * lam * sin φ =
      sin θ ^ 2 * Fa θ f φ + (1 - cos φ) / 2 - cos θ := by
    rw [Fa, hfφ, fI]
    field_simp
    linear_combination 2 * hτ
  -- `G(0) = λ - 1/s²`
  have hG0 : Ga θ f 0 = lam - (1 / sin θ) ^ 2 := by
    have h5 : f θ = gI θ lam 0 := by simpa using (phaseI_of_root hc).2 0 ⟨le_rfl, hφ0.le⟩
    rw [Ga_eq, sub_zero, Fa, h5]
    simp only [gI, sin_zero, cos_zero, sub_zero, tan_half_eq hs.ne']
    field_simp
    ring
  have hs2 : 0.8775 < sin θ ^ 2 := by nlinarith
  have hs1 : 0.93 < sin θ := by nlinarith
  have hs1' : sin θ ≤ 1 := sin_le_one θ
  -- (P0)
  have P0 : φ + 2 * (θ - ψ - φ) ≤ π := by
    rcases lt_or_ge ψ (θ / 2) with hψ | hψ
    · have := hB.L_le hψ
      nlinarith [pi_pos]
    · linarith
  -- `V < 1` (Lemma 16.1.1), from the clearance of the niche boundary
  have hVlt : Fa θ f ψ < 1 := by
    have S := oSetup_of_root hθ hc P0 P1
    simpa only [Ga_eq, sub_sub_cancel] using S.Ga_T_lt_one
  -- the phase angle: `sin φ ≥ 𝗸/λ > 4𝗸/11`
  set η := θ - π / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < π / 6 := by rw [hη]; linarith
  have hsη : sin η = -cos θ := by rw [hη, sin_sub_pi_div_two]
  have hcη : cos η = sin θ := by rw [hη, cos_sub_pi_div_two]
  set k := -cos θ / sin θ with hk
  have hks : k * sin θ = -cos θ := by rw [hk]; field_simp
  have htan : η ≤ k := by
    have := le_tan hη0.le (by linarith [pi_pos])
    rwa [tan_eq_sin_div_cos, hsη, hcη] at this
  have hlam := hB.lam_lt
  have hlam0 := hB.lam_ge
  have hsp : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hk4 : 4 / 11 * k < sin φ := by
    have h1 : -cos θ ≤ sin θ * lam * sin φ := by
      rw [hlamsin]
      have := mul_pos (pow_pos hs 2) hu0
      linarith [cos_le_one φ]
    have h3 : k ≤ lam * sin φ := by
      have : k * sin θ ≤ lam * sin φ * sin θ := by rw [hks]; linarith
      exact le_of_mul_le_mul_right this hs
    have h4 : lam * sin φ < 11 / 4 * sin φ := mul_lt_mul_of_pos_right hlam hsp
    linarith
  have hsinφ : 4 / 11 * η < sin φ := by linarith
  have hφs : sin φ ≤ φ := sin_le hφ0.le
  -- `H_* - Φ < 5/6`
  have hhalf : θ / 2 - φ < 5 / 6 := by
    have h3 := eta_bound (k := k) hη0 hη1 (by rw [hsη]; exact ha) (by rw [hcη, hsη]; exact hks)
    have := pi_lt_d6
    rw [hη] at h3
    linarith
  refine ⟨P0, P1, ?_, ?_, ?_, ?_, hB.u_lt⟩
  · -- (P2), first half
    linarith [hB.V_gt]
  · -- (P2), second half
    rcases lt_or_ge ψ (θ / 2) with hψ | hψ
    · have hm : θ / 2 ∈ Icc φ (θ - ψ) := ⟨hφm.le, by linarith⟩
      rw [Fa_phaseII h0 hπ hc hm]
      have key := phaseII_lt_one (a := -cos θ) (s := sin θ) (x := θ / 2 - φ)
        (u := Fa θ f φ) (by linarith) ha hs (by linarith) (by linarith) hhalf hB.u_lt
      have e1 : -1 / cos θ = 1 / -cos θ := by rw [div_neg, neg_div]
      have e2 : 1 / cos θ = -(1 / -cos θ) := by rw [div_neg, neg_neg]
      have e3 : cos θ / sin θ * (θ / 2 - φ) = -(-cos θ / sin θ) * (θ / 2 - φ) := by ring
      rw [e1, e2, e3]
      linarith
    · exact (P1.monotoneOn ⟨hφm.le, by linarith⟩ ⟨hφψ.le, hψθ.le⟩ hψ).trans_lt hVlt
  · -- (P3)
    have hG0' : 5 / 6 < Ga θ f 0 := by
      rw [hG0]
      have : (1 / sin θ) ^ 2 < 1.14 := by
        rw [div_pow, one_pow, div_lt_iff₀ (by positivity)]; nlinarith
      linarith [hB.lam_ge]
    exact P3_aux hs1 hs1' hG0' hB.v_lt
  · -- (P4)
    have hθφ : θ - φ - π / 2 = η - φ := by rw [hη]; ring
    rw [hθφ]
    rcases le_total (η - φ) 0 with h | h
    · rw [max_eq_right h]; simpa using hsp
    · rw [max_eq_left h]
      have h1 : η - φ ≤ 7 / 11 * η := by linarith
      have h2 : (η - φ) ^ 2 ≤ (7 / 11 * η) ^ 2 := pow_le_pow_left₀ h h1 2
      have h3 : Ga θ f φ * (η - φ) ^ 2 ≤ 5 / 3 * (η - φ) ^ 2 :=
        mul_le_mul_of_nonneg_right hB.v_lt.le (sq_nonneg _)
      have h4 : 5 / 3 * (7 / 11 * η) ^ 2 < 4 / 11 * η := by
        have hb : 245 / 363 * η < 4 / 11 := by linarith [pi_lt_d2]
        have e : 5 / 3 * (7 / 11 * η) ^ 2 = 245 / 363 * η * η := by ring
        rw [e]
        exact mul_lt_mul_of_pos_right hb hη0
      have h5 : 5 / 3 * (η - φ) ^ 2 ≤ 5 / 3 * (7 / 11 * η) ^ 2 := by linarith
      linarith

end Derive

/-- **Theorem 13.6.3(e)** from Lemma 16.1.2. -/
theorem fiveValidity_of (h : FiveBoundsAll) : FiveValidity := by
  rintro θ hθ ⟨φ, ψ, lam⟩ hc
  exact fiveConditions_of_bounds hθ hc (h θ ⟨hθ.1.le, hθ.2⟩ _ hc)

/-- **`ObtuseSigma` on `(π/2, θ₂)`** from Theorem 13.6.3(b) (`FiveUnique`) and Lemma 16.1.2
(`FiveBoundsAll`). -/
theorem obtuseSigma_of_bounds (hU : FiveUnique) (h : FiveBoundsAll) :
    ∀ θ : ℝ, π / 2 < θ → θ < θ₂ → ObtuseSigma θ :=
  obtuseSigma_of hU (lamBounds_of h) (fiveValidity_of h)

end FiveSofa

end AngledSofa
