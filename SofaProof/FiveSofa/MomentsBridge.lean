import SofaProof.FiveSofa.MomentsAbstract
import SofaProof.FiveSofa.BoundsMain

/-!
# From the five-phase roots to the moment equations (16.1.3), and Lemma 16.1.2

At a root `(φ, ψ, λ)` of either order on `[π/2, θ₂)` we put, in the time `x = t - φ`,
`L = θ - ψ - φ`, `s = sin θ`, `𝖺 = -cos θ`, `τ = tan (θ/2)`:

* `X(x) = (fMid(φ + x) - τ)/s`, the arm `F` on phase II;
* `Y₁(x) = (gII(φ + x) - τ)/s`, the reflected arm while the first tail touches;
* `Z(x) = (fMid(θ - φ - x) - τ)/s`, the reflected arm on the middle piece of the Gerver order.

For the Gerver order the cut is `d = ψ - φ` and `Y₂ = Z`; the junction `fIV(θ - φ) = gI(φ)`
makes the reflected arm equal to `gII` before the cut (`fIV_reflect_sub_gII`).  For the obtuse
order `d = L`, and `Y₂` is any solution of the free equation that continues `Y₁` (it plays no
role).  The matching conditions give the sine and cosine moments (Proposition 10.2.4), so
`MomentSetup` holds (`momentSetup_of_root`).  `MomentsAbstract.lean` then gives the fields
`u_lt`, `V_gt`, `v_sharp` and `Y_anti` of `FiveBoundsMain` (Lemma 16.1.2).

The two remaining fields are stated as named hypotheses:
* `GerverLengthBound`: at a Gerver-order root, `L ≤ H_max = θ₂/2` (the hypothesis
  `0 < L ≤ H_max` of Lemma 16.1.2);
* `ObtuseMiddleMono`: at an obtuse-order root, `F` increases strictly on the middle piece
  `[θ - ψ, ψ]` (Lemma 13.4.2 with `0 < U < V < 1`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

open Real Set FivePhase ObtuseFive Moments

/-- Shifting an interval integral to the time `x = t - φ`. -/
theorem moment_shift {F P g : ℝ → ℝ} {φ L : ℝ} (hL : 0 ≤ L)
    (hFP : ∀ x ∈ Icc 0 L, F (φ + x) = P x) :
    ∫ x in (0 : ℝ)..L, P x * g x = ∫ t in φ..φ + L, F t * g (t - φ) := by
  have := intervalIntegral.integral_comp_add_left (fun t => F t * g (t - φ)) φ (a := 0) (b := L)
  simp only [add_sub_cancel_left, add_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hL] at hx
  simp only [hFP x hx]

variable {θ : ℝ}

theorem hasDerivAt_Xarm (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    HasDerivAt (fun x => (fMid θ φ lam (φ + x) - tan (θ / 2)) / sin θ)
      ((1 - -cos θ * ((fMid θ φ lam (φ + x) - tan (θ / 2)) / sin θ)) / sin θ) x := by
  have h1 := (hasDerivAt_fMid θ φ lam (φ + x)).comp x ((hasDerivAt_id x).const_add φ)
  have := (h1.sub_const (tan (θ / 2))).div_const (sin θ)
  refine this.congr_deriv ?_
  have ht := tau_one_add (θ := θ) hs
  field_simp
  linear_combination ht

theorem hasDerivAt_Y₁arm (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    HasDerivAt (fun x => (gII θ φ lam (φ + x) - tan (θ / 2)) / sin θ)
      ((-cos θ * ((gII θ φ lam (φ + x) - tan (θ / 2)) / sin θ) -
        (1 + (fMid θ φ lam (φ + x) - tan (θ / 2)) / sin θ) / 2) / sin θ) x := by
  have h1 := (hasDerivAt_gII θ φ lam (φ + x)).comp x ((hasDerivAt_id x).const_add φ)
  have := (h1.sub_const (tan (θ / 2))).div_const (sin θ)
  refine this.congr_deriv ?_
  have ht := tau_one_add (θ := θ) hs
  field_simp
  linear_combination (-2 : ℝ) * ht

theorem hasDerivAt_Zarm (hs : sin θ ≠ 0) (φ lam x : ℝ) :
    HasDerivAt (fun x => (fMid θ φ lam (θ - (φ + x)) - tan (θ / 2)) / sin θ)
      ((-cos θ * ((fMid θ φ lam (θ - (φ + x)) - tan (θ / 2)) / sin θ) - 1) / sin θ) x := by
  have h1 := (hasDerivAt_fMid θ φ lam (θ - (φ + x))).comp x
    (((hasDerivAt_id x).const_add φ).const_sub θ)
  have := (h1.sub_const (tan (θ / 2))).div_const (sin θ)
  refine this.congr_deriv ?_
  have ht := tau_one_add (θ := θ) hs
  field_simp
  linear_combination (-1 : ℝ) * ht

/-! ### The arms at a root -/

/-- The arm `X = F(φ + x)` on phase II. -/
def Xa (θ φ lam x : ℝ) : ℝ := (fMid θ φ lam (φ + x) - tan (θ / 2)) / sin θ

/-- The reflected arm `Y₁ = (gII(φ + x) - τ)/s` while the first tail touches. -/
def Y₁a (θ φ lam x : ℝ) : ℝ := (gII θ φ lam (φ + x) - tan (θ / 2)) / sin θ

/-- The reflected arm `(fMid(θ - φ - x) - τ)/s` on the middle piece of the Gerver order. -/
def Za (θ φ lam x : ℝ) : ℝ := (fMid θ φ lam (θ - (φ + x)) - tan (θ / 2)) / sin θ

/-- For the obtuse order: a solution of the free equation continuing `Y₁` at `x = L`. -/
def Y₂o (θ φ ψ lam x : ℝ) : ℝ :=
  Za θ φ lam x + (Y₁a θ φ lam (θ - ψ - φ) - Za θ φ lam (θ - ψ - φ)) *
    exp (-cos θ / sin θ * (x - (θ - ψ - φ)))

/-- The trigonometric facts on `[π/2, θ₂)`. -/
theorem trig_facts (hθ : θ ∈ Ico (π / 2) θ₂) :
    0 < sin θ ∧ sin θ ^ 2 + (-cos θ) ^ 2 = 1 ∧ 0 ≤ -cos θ ∧ -cos θ < 7 / 20 ∧ θ < π ∧
      θ < 2 * π / 3 := by
  have hθ₁ : θ < 2 * π / 3 := hθ.2.trans θ₂_lt_two_pi_div_three
  have hπ : θ < π := by linarith [pi_pos]
  refine ⟨sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, hθ.1]) hπ, by rw [neg_sq]; exact sin_sq_add_cos_sq θ,
    neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [pi_pos])),
    ThreePhaseMatch.neg_cos_lt_of_le_θ₂ hθ.1 hθ.2.le, hπ, hθ₁⟩

/-- `L ≤ θ₂/2` gives `L ≤ 0.966`, since `θ₂ < θ* = arccos (-7/20)`. -/
theorem le_966_of {L : ℝ} (h0 : 0 < L) (h : L ≤ θ₂ / 2) : L ≤ 0.966 := by
  have h1 := ThreePhaseMatch.θ₂_lt_θStar
  have h2 := ThreePhaseMatch.θStar_bounds
  have hc := cos_lt_cos_of_nonneg_of_le_pi (by linarith) h2.2.le (show 2 * L < ThreePhaseMatch.θStar by linarith)
  rw [ThreePhaseMatch.cos_θStar] at hc
  exact le_of_cos_two_mul h0 (by linarith) hc

variable {φ ψ lam : ℝ}

theorem Xa_zero : Xa θ φ lam 0 = (fI θ lam φ - tan (θ / 2)) / sin θ := by
  simp [Xa, fMid_self]

theorem Y₁a_zero : Y₁a θ φ lam 0 = (gI θ lam φ - tan (θ / 2)) / sin θ := by
  simp [Y₁a, gII_self]

/-- **`MomentSetup` at a Gerver-order root** (the bridge (16.1.3), Gerver order). -/
theorem momentSetup_gerver (hθ : θ ∈ Ico (π / 2) θ₂) (h : GerverTypeRoot θ φ ψ lam)
    (hL : θ - ψ - φ ≤ θ₂ / 2) :
    MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) (ψ - φ) ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Xa θ φ lam) (Y₁a θ φ lam) (Za θ φ lam) ∧
      ∀ x ∈ Icc 0 (θ - ψ - φ),
        Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) = pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts hθ
  have hroot := h
  obtain ⟨hφ, hφψ, hψ, hM⟩ := h
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := hM.1
  obtain ⟨-, hI, hR⟩ := (gerverTypeMatch_iff' hθ0 hπ hφ hφψ hψ).mp hM
  have hL0 : 0 < θ - ψ - φ := by linarith
  have hrefl : ∀ t, fIV θ φ ψ lam (θ - t) = gII θ φ lam t := fun t => by
    have := fIV_reflect_sub_gII θ φ ψ lam t
    rw [hJ, sub_self, mul_zero] at this
    linarith
  have hGa : ∀ t, Ga θ (obtuseFivePhaseArm θ φ ψ lam) t = armG θ φ ψ lam t := fun t => by
    simp only [Ga, armG, obtuseFivePhaseArm, if_pos hψ]
  have hpw : ∀ x ∈ Icc 0 (θ - ψ - φ),
      armG θ φ ψ lam (φ + x) = pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x := by
    intro x hx
    simp only [armG, pw]
    by_cases hxd : x ≤ ψ - φ
    · rw [if_pos hxd, Y₁a]
      congr 1
      by_cases hx' : θ - (φ + x) ≤ θ - ψ
      · rw [fivePhaseArm_of_mid (by linarith) hx', show θ - (φ + x) = θ - ψ by linarith, ← fIV_self,
          ← hrefl, show φ + x = ψ by linarith]
      · rw [fivePhaseArm_of_IV (by linarith) (by linarith) (by linarith [hx.1]), hrefl]
    · rw [if_neg hxd, Za, fivePhaseArm_of_mid (by linarith [hx.2]) (by linarith)]
  have hshift : φ + (θ - ψ - φ) = θ - ψ := by ring
  refine ⟨⟨hs, hsa, ha0, ha1, hL0, le_966_of hL0 hL, by linarith, by linarith,
    div_pos (by linarith [(gerver_signs hθ.1 hθ₁ hroot).1]) hs, Xa_zero,
    fun x => hasDerivAt_Xarm hs.ne' φ lam x, fun x => hasDerivAt_Y₁arm hs.ne' φ lam x,
    fun x => hasDerivAt_Zarm hs.ne' φ lam x, ?_, ?_, ?_⟩, fun x hx => by rw [hGa, hpw x hx]⟩
  · simp only [Y₁a, Za, show φ + (ψ - φ) = ψ by ring, ← hrefl ψ, fIV_self]
  · refine (moment_shift (F := fun t => armG θ φ ψ lam t - 1)
      (P := fun x => pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x - 1) (g := sin) hL0.le
      (fun x hx => by rw [hpw x hx])).trans ?_
    rw [hshift]
    exact hI
  · refine (moment_shift (F := fun t => armG θ φ ψ lam t - 1)
      (P := fun x => pw (ψ - φ) (Y₁a θ φ lam) (Za θ φ lam) x - 1) (g := cos) hL0.le
      (fun x hx => by rw [hpw x hx])).trans ?_
    rw [hshift]
    have : momentR θ φ ψ lam = 0 := hR
    rw [momentR, sub_eq_zero] at this
    rw [this]; field_simp

/-- **`MomentSetup` at an obtuse-order root** (the bridge (16.1.3), `d = L`). -/
theorem momentSetup_obtuse (hθ : θ ∈ Ico (π / 2) θ₂) (h : ObtuseTypeRoot θ φ ψ lam) :
    MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) (θ - ψ - φ) ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Xa θ φ lam) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) ∧
      ∀ x ∈ Icc 0 (θ - ψ - φ), Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) =
        pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x := by
  obtain ⟨hs, hsa, ha0, ha1, hπ, hθ₁⟩ := trig_facts hθ
  have hroot := h
  obtain ⟨hφ, h1, h2, hM⟩ := h
  obtain ⟨hJ, hI, hR⟩ :=
    (obtuseTypeMatch_iff hθ.1 hπ hφ.le (by linarith) h1 (by linarith)).mp hM
  have hL0 : 0 < θ - ψ - φ := by linarith
  have hL2 : θ - ψ - φ ≤ θ₂ / 2 := by linarith [hθ.2]
  have hpw : ∀ x ∈ Icc 0 (θ - ψ - φ), pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x =
      Y₁a θ φ lam x := fun x hx => MomentSetup.pw_of_le hx.2
  have hGa : ∀ x ∈ Icc 0 (θ - ψ - φ), Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) =
      Y₁a θ φ lam x := by
    intro x hx
    simp only [Ga, Y₁a, obtuseFivePhaseArm, if_neg (not_lt.mpr h1)]
    rw [obtuseTypeArm_reflect hθ.1 hπ hφ.le (by linarith) h1 hJ (by linarith [hx.1])
      (by linarith [hx.2])]
  have hshift : φ + (θ - ψ - φ) = θ - ψ := by ring
  have hF : ∀ x ∈ Icc 0 (θ - ψ - φ), (fun t => (gII θ φ lam t - tan (θ / 2)) / sin θ - 1) (φ + x) =
      pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x - 1 := fun x hx => by
    rw [hpw x hx]; rfl
  refine ⟨⟨hs, hsa, ha0, ha1, hL0, le_966_of hL0 hL2, hL0.le, le_rfl,
    div_pos (by linarith [(obtuse_signs hθ.1 hθ₁ hroot).1]) hs, Xa_zero,
    fun x => hasDerivAt_Xarm hs.ne' φ lam x, fun x => hasDerivAt_Y₁arm hs.ne' φ lam x,
    fun x => ?_, ?_, ?_, ?_⟩, fun x hx => by rw [hGa x hx, hpw x hx]⟩
  · have he : HasDerivAt (fun x => exp (-cos θ / sin θ * (x - (θ - ψ - φ))))
        (exp (-cos θ / sin θ * (x - (θ - ψ - φ))) * (-cos θ / sin θ)) x := by
      simpa using (((hasDerivAt_id x).sub_const (θ - ψ - φ)).const_mul (-cos θ / sin θ)).exp
    refine ((hasDerivAt_Zarm hs.ne' φ lam x).add (he.const_mul
      (Y₁a θ φ lam (θ - ψ - φ) - Za θ φ lam (θ - ψ - φ)))).congr_deriv ?_
    simp only [Y₂o, Za]
    field_simp
    ring
  · simp [Y₂o]
  · refine (moment_shift (F := fun t => (gII θ φ lam t - tan (θ / 2)) / sin θ - 1) (φ := φ)
      (P := fun x => pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x - 1)
      (g := sin) hL0.le hF).trans ?_
    rw [hshift]
    exact hI
  · refine (moment_shift (F := fun t => (gII θ φ lam t - tan (θ / 2)) / sin θ - 1) (φ := φ)
      (P := fun x => pw (θ - ψ - φ) (Y₁a θ φ lam) (Y₂o θ φ ψ lam) x - 1)
      (g := cos) hL0.le hF).trans ?_
    rw [hshift]
    have : momentRO θ φ ψ lam = 0 := hR
    rw [momentRO, sub_eq_zero] at this
    rw [this]; field_simp

/-- **`MomentSetup` at a root of either order**, given `L ≤ H_max` for the Gerver order. -/
theorem momentSetup_of_root (hθ : θ ∈ Ico (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hL : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2) :
    ∃ d Y₂, MomentSetup (-cos θ) (sin θ) (θ - ψ - φ) d ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Xa θ φ lam) (Y₁a θ φ lam) Y₂ ∧
      ∀ x ∈ Icc 0 (θ - ψ - φ), Ga θ (obtuseFivePhaseArm θ φ ψ lam) (φ + x) =
        pw d (Y₁a θ φ lam) Y₂ x := by
  rcases hc with hG | hO
  · exact ⟨_, _, momentSetup_gerver hθ hG (hL hG.2.2.1)⟩
  · exact ⟨_, _, momentSetup_obtuse hθ hO⟩

/-- **Lemma 16.1.2, the moment bounds** at a root of either order on `[π/2, θ₂)`, given
`L ≤ H_max` for the Gerver order: `u < 1/6`, `2/3 < V`, `v - 1 ≤ 2 L p₀/3` and `Y' < 0`. -/
theorem moment_bounds_of_root (hθ : θ ∈ Ico (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hL : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2) :
    Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ < 1 / 6 ∧
      2 / 3 < Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ ∧
      Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ - 1 ≤
        2 / 3 * (θ - ψ - φ) * ((1 + cos θ) / sin θ) ∧
      StrictAntiOn (Ga θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc φ (θ - ψ)) := by
  obtain ⟨d, Y₂, hS, hpw⟩ := momentSetup_of_root hθ hc hL
  have hφ0 : 0 ≤ φ := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h.le
  have hFa : Fa θ (obtuseFivePhaseArm θ φ ψ lam) φ = (fI θ lam φ - tan (θ / 2)) / sin θ := by
    rw [Fa, (phaseI_of_root hc).1 φ ⟨hφ0, le_rfl⟩]
  have hL0 := hS.L_pos
  have hv : Ga θ (obtuseFivePhaseArm θ φ ψ lam) φ = Y₁a θ φ lam 0 := by
    have := hpw 0 ⟨le_rfl, hL0.le⟩
    rwa [add_zero, MomentSetup.pw_of_le hS.d_nonneg] at this
  have hV : Fa θ (obtuseFivePhaseArm θ φ ψ lam) ψ = pw d (Y₁a θ φ lam) Y₂ (θ - ψ - φ) := by
    have := hpw (θ - ψ - φ) ⟨hL0.le, le_rfl⟩
    rw [show φ + (θ - ψ - φ) = θ - ψ by ring, Ga_eq, sub_sub_cancel] at this
    exact this
  refine ⟨by rw [hFa]; exact hS.u_lt, by rw [hV]; exact hS.V_gt, ?_, ?_⟩
  · rw [hv]
    convert hS.v_sharp using 3
    ring
  · intro x hx y hy hxy
    have ex := hpw (x - φ) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have ey := hpw (y - φ) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [add_sub_cancel] at ex ey
    rw [ex, ey]
    exact hS.Y_anti ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)

/-! ### The remaining fields of `FiveBoundsMain` -/

/-- **The length bound for the Gerver order**: at a Gerver-order root on `[π/2, θ₂)`,
`L = θ - ψ - φ ≤ H_max = θ₂/2` (the hypothesis `0 < L ≤ H_max` of Lemma 16.1.2; Section 16.4.3,
"Continuation from the right angle": the Gerver branch keeps `M < L < H_max`). -/
def GerverLengthBound : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam : ℝ, GerverTypeRoot θ φ ψ lam → θ - ψ - φ ≤ θ₂ / 2

/-- **The middle piece of the obtuse order**: at an obtuse-order root on `[π/2, θ₂)`, `F`
increases strictly on `[θ - ψ, ψ]` (Lemma 13.4.2 with `0 < U < V < 1`, used in Section 16.5
for (P1)). -/
def ObtuseMiddleMono : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ φ ψ lam : ℝ, ObtuseTypeRoot θ φ ψ lam →
    StrictMonoOn (Fa θ (obtuseFivePhaseArm θ φ ψ lam)) (Icc (θ - ψ) ψ)

/-- **`FiveBoundsMainAll`** (Lemma 16.1.2 at every root) from the length bound for the Gerver
order and the monotonicity of the middle piece for the obtuse order. -/
theorem fiveBoundsMainAll_of (hL : GerverLengthBound) (hM : ObtuseMiddleMono) :
    FiveBoundsMainAll := by
  rintro θ hθ ⟨φ, ψ, lam⟩ hc
  have hL' : ψ < θ / 2 → θ - ψ - φ ≤ θ₂ / 2 := fun hψ => by
    rcases hc with hG | hO
    · exact hL θ hθ φ ψ lam hG
    · exact absurd hO.2.1 (not_le.mpr hψ)
  obtain ⟨h1, h2, h3, h4⟩ := moment_bounds_of_root hθ hc hL'
  refine ⟨h1, h2, h3, h4, hL', fun hψ => ?_⟩
  rcases hc with hG | hO
  · exact absurd hG.2.2.1 (not_lt.mpr hψ)
  · exact hM θ hθ φ ψ lam hO

end FiveSofa

end AngledSofa
