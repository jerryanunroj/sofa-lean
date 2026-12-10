import SofaProof.Paper.Ch03Strips
import SofaProof.Obtuse.GobtuseMem
import SofaProof.Acute.Uniq2RegOne
import SofaProof.Acute.Uniq2RegFive
import SofaProof.Assembly

/-!
# Theorem 12.4.4: the unique strip orientation

**Theorem 12.4.4** (The unique strip orientation). Let `Z = S_θ` with `0 < θ ≤ φ*`, or
`Z = G_θ` with `φ* < θ ≤ π/2`.
(a) `w_{π/2}(Z) = 1`, and `w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`.
(b) If `S` is a moving sofa and `g(p) = R_ψ p + v` is a rigid motion with `g(S) = Z`, then
`ψ ∈ πℤ`. In particular, if `|ψ| < π`, then `S = Z − v` is a translate of `Z`.

In Lean both cases are `G θ` for `0 < θ ≤ π/2` (`G_of_le`, `G_of_lt`); the width is
`Sofa.width Z r = h_Z(r) + h_Z(r + π)`, and `R_ψ` is `o.rotation ψ`.

The proof follows the printed one. The four contacts of the candidate cap are, in the
coordinates of the specification (where the outer corner starts at `(tan(θ/2), 1)`):
* one phase: `T_L = c_β(0) = (m − 1/s, 1)`, `V_R = c_α(0) = (1/s, 0)`,
  `T_R = c_α(θ) = (m + 1/s, 1)`, `V_L = c_β(θ) = (2m − 1/s, 0)`, with `m = 1/s − F(θ)`;
* five phases: `T_L = c_β(0)`, `V_R = c_α(0)`, `T_R = c_α(θ)` and `V_L = c_β(θ)`, the mirror
  image of `V_R` (`inCap_mirror`).
They lie in `Z` because they lie in the cap and avoid the niche (`onePhaseSofa_eq`,
`fivePhaseSofa_eq_graph`). Both horizontal displacements equal `c/s + f(θ) > (1 + c)/s ≥ 1`,
since the arm increases strictly from `f(0) = 1/s` (Lemma 10.6.1, `strictMonoOn_arm`; in the
one-phase case `F(θ) > 0`). Lemma 3.4.1(a) (`lem341a`) gives (a). For (b) the image of the
vertical direction under `R_ψ` has width at most one on `Z`, so by (a) it is vertical.

Main results: `thm1244a_onePhase`, `thm1244a_fivePhase`, `thm1244a`, `thm1244b`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-! ## Widths from four contacts -/

theorem coord_zero (a b : ℝ) : (!₂[a, b] : ℝ²) 0 = a := by simp
theorem coord_one (a b : ℝ) : (!₂[a, b] : ℝ²) 1 = b := by simp

/-- Lemma 3.4.1(a) together with the vertical width: a compact `Z ⊆ {0 ≤ y ≤ 1}` with two
ceiling and two floor points whose diagonals have horizontal displacement `> 1` has vertical
width one and width `> 1` in every other direction of `[0, π]`. -/
theorem width_of_four_contacts {Z : Set ℝ²} (hZ : IsCompact Z) (hP : Z ⊆ Hstrip)
    {Tp Tm Vp Vm : ℝ²} (hTp : Tp ∈ Z) (hTm : Tm ∈ Z) (hVp : Vp ∈ Z) (hVm : Vm ∈ Z)
    (hTp1 : Tp 1 = 1) (hTm1 : Tm 1 = 1) (hVp1 : Vp 1 = 0) (hVm1 : Vm 1 = 0)
    (hp : 1 < Vp 0 - Tp 0) (hm : 1 < Tm 0 - Vm 0) :
    width Z (π / 2) = 1 ∧ ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r := by
  refine ⟨le_antisymm ?_ ?_, lem341a hZ hP hTp hTm hVp hVm hTp1 hTm1 hVp1 hVm1 hp hm⟩
  · refine (width_le_one_iff hZ ⟨_, hTp⟩ _).2 fun p hp q hq => ?_
    rw [inner_u_pi_div_two]
    have h1 := hP hp
    have h2 := hP hq
    simp only [Hstrip, mem_ofPred_eq, PiLp.sub_apply] at h1 h2 ⊢
    linarith [h1.2, h2.1]
  · have h1 := le_supportFn hZ hTp (π / 2)
    have h2 := le_supportFn hZ hVp (π / 2 + π)
    rw [inner_u_pi_div_two, hTp1] at h1
    rw [u_add_pi, inner_neg_right, inner_u_pi_div_two, hVp1, neg_zero] at h2
    rw [width]
    linarith

/-- Every specification sofa lies in the horizontal strip `{0 ≤ y ≤ 1}`. -/
theorem sofaOfArm_subset_Hstrip (θ : ℝ) (f : ℝ → ℝ) : sofaOfArm θ f ⊆ Hstrip := fun p hp => by
  have h := sofaOfArm_subset_firstArm θ f hp
  rw [mem_firstArm] at h
  exact ⟨h.2.1, h.2.2⟩

/-! ## The one-phase sofa -/

section OnePhase

open AngledSofa.OnePhase

variable {θ : ℝ}

/-- The four contacts of the one-phase cap lie in `S_θ`. -/
theorem onePhase_contacts (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    !₂[m θ - 1 / sin θ, 1] ∈ onePhaseSofa θ ∧ !₂[1 / sin θ, 0] ∈ onePhaseSofa θ ∧
      !₂[m θ + 1 / sin θ, 1] ∈ onePhaseSofa θ ∧ !₂[2 * m θ - 1 / sin θ, 0] ∈ onePhaseSofa θ := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hs := sin_pos_of_acute h0 h1
  have hc := cos_pos_of_acute h0 h1
  have hm0 : (0 : ℝ) ∈ Icc 0 θ := ⟨le_rfl, h0.le⟩
  have hmθ : θ ∈ Icc 0 θ := ⟨h0.le, le_rfl⟩
  -- a ceiling point outside the niche
  have hceil : ∀ x : ℝ, ¬ (x ∈ Ioo (2 * m θ) 0 ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) < Yq θ x) := by
    rintro x ⟨hx, -, hy⟩
    have hσ := (σq_spec h0 h1 (Ioo_subset_Icc_self hx)).1
    have := Q2_le_one h0 h1 hσ
    rw [Yq] at hy
    linarith
  have hpos : 0 < 1 / sin θ := by positivity
  have hmem : ∀ x y : ℝ, InCap θ x y → ¬ (x ∈ Ioo (2 * m θ) 0 ∧ 0 ≤ y ∧ y < Yq θ x) →
      !₂[x, y] ∈ onePhaseSofa θ := by
    intro x y hxy hn
    rw [onePhaseSofa_eq h0 hφ, mem_sdiff]
    exact ⟨by simpa [cap] using hxy, by simpa using hn⟩
  refine ⟨hmem _ _ ?_ (hceil _), hmem _ _ ?_ ?_, hmem _ _ ?_ (hceil _), hmem _ _ ?_ ?_⟩
  · have := inCap_Cb h0 h1 hm0
    rwa [Cb1_zero hc.ne', Cb2_zero hc.ne'] at this
  · have := inCap_Ca h0 h1 hm0
    rwa [Ca1_zero, Ca2_zero hs.ne'] at this
  · rintro ⟨hx, -⟩; linarith [hx.2]
  · have := inCap_Ca h0 h1 hmθ
    rwa [Ca1_self hc.ne', Ca2_self hc.ne'] at this
  · have := inCap_Cb h0 h1 hmθ
    rwa [Cb1_eq, sub_self, Ca1_zero, Cb2_self hs.ne'] at this
  · rintro ⟨hx, -⟩; linarith [hx.1]

/-- **Theorem 12.4.4(a)** for `Z = S_θ`, `0 < θ ≤ φ*`. -/
theorem thm1244a_onePhase (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    width (onePhaseSofa θ) (π / 2) = 1 ∧
      ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width (onePhaseSofa θ) r := by
  have h1 : θ < π / 2 := lt_of_le_of_lt hφ φStar_lt_pi_div_two'
  have hπ : θ < π := by linarith [pi_pos]
  have hs := sin_pos_of_acute h0 h1
  obtain ⟨hTL, hVR, hTR, hVL⟩ := onePhase_contacts h0 hφ
  have hF := F_pos h0 h1 h0.le
  have hs1 : 1 ≤ 1 / sin θ := by rw [le_div_iff₀ hs, one_mul]; exact sin_le_one θ
  have hD : m θ = 1 / sin θ - F θ θ := rfl
  refine width_of_four_contacts (isCompact_sofaOfArm h0 hπ _) (sofaOfArm_subset_Hstrip θ _)
    hTL hTR hVR hVL (coord_one _ _) (coord_one _ _) (coord_one _ _) (coord_one _ _) ?_ ?_
  · rw [coord_zero, coord_zero]; linarith
  · rw [coord_zero, coord_zero]; linarith

end OnePhase

/-! ## The five-phase sofa -/

section FivePhase

open AngledSofa.FiveSofa AngledSofa.FiveSofa.RA AngledSofa.FiveSofa.RA.Setup

variable {θ φ ψ lam : ℝ}

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- The four contacts of the five-phase cap lie in `G_θ`. -/
theorem fivePhase_contacts (S : FiveSofa.RA.Setup θ φ ψ lam) (hH : FiveHeight θ φ ψ lam) :
    !₂[FiveSofa.Cb1 θ 𝔣 0, 1] ∈ fivePhaseSofa θ φ ψ lam ∧
      !₂[FiveSofa.Ca1 θ 𝔣 0, 0] ∈ fivePhaseSofa θ φ ψ lam ∧
      !₂[FiveSofa.Ca1 θ 𝔣 θ, 1] ∈ fivePhaseSofa θ φ ψ lam ∧
      !₂[Mid θ 𝔣 - FiveSofa.Ca1 θ 𝔣 0, 0] ∈ fivePhaseSofa θ φ ψ lam := by
  have hmem : ∀ x y : ℝ, FiveSofa.InCap θ 𝔣 x y →
      ¬ (x ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧ 0 ≤ y ∧ y < sigH θ φ ψ lam x) →
      !₂[x, y] ∈ fivePhaseSofa θ φ ψ lam := by
    intro x y hxy hn
    rw [S.fivePhaseSofa_eq_graph hH, mem_sdiff]
    exact ⟨by simpa [FiveSofa.cap] using hxy, by simpa using hn⟩
  have hCa := S.Ca1_le (a := 0) (b := θ) le_rfl S.h0.le le_rfl
  have hVR : FiveSofa.InCap θ 𝔣 (FiveSofa.Ca1 θ 𝔣 0) 0 := by
    have := S.inCap_Ca ⟨le_rfl, S.h0.le⟩
    rwa [S.Ca2_zero] at this
  have hCb := S.Cb1_zero_eq
  rw [S.ED1_zero, S.EB1_self] at hmem
  refine ⟨hmem _ _ ?_ ?_, hmem _ _ hVR ?_, hmem _ _ ?_ ?_, hmem _ _ (FiveSofa.RA.inCap_mirror S.hf hVR) ?_⟩
  · have := S.inCap_Cb_zero
    rwa [S.Cb2_zero] at this
  · rintro ⟨hx, -⟩; exact lt_irrefl _ hx.1
  · rintro ⟨hx, -⟩; linarith [hx.2]
  · have := S.inCap_Ca_self
    rwa [S.Ca2_self] at this
  · rintro ⟨hx, -⟩; exact lt_irrefl _ hx.2
  · rintro ⟨hx, -⟩; linarith [hx.1]

/-- **Theorem 12.4.4(a)** for the five-phase sofa of any constants with `FivePhaseSpec`,
`φ* < θ ≤ π/2`. -/
theorem thm1244a_fivePhase (hθ : φStar < θ) (h1 : θ ≤ π / 2)
    (hspec : FivePhaseSpec θ φ ψ lam) :
    width (fivePhaseSofa θ φ ψ lam) (π / 2) = 1 ∧
      ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width (fivePhaseSofa θ φ ψ lam) r := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  have hπ : θ < π := by linarith [pi_pos]
  have S : FiveSofa.RA.Setup θ φ ψ lam := ⟨h0, h1, hspec⟩
  have hH : FiveHeight θ φ ψ lam :=
    fiveHeight h0 h1 hspec (two_mul_add_pi_le_of_root hθ h1 hspec.root)
  obtain ⟨hTL, hVR, hTR, hVL⟩ := fivePhase_contacts S hH
  have hs := S.hs
  have hc := S.hc
  have hf := S.strictMonoOn_arm ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  rw [S.arm_zero] at hf
  -- the common displacement `c/s + f(θ)`
  have hdisp : FiveSofa.Ca1 θ 𝔣 0 - FiveSofa.Cb1 θ 𝔣 0 = cos θ / sin θ + 𝔣 θ := by
    rw [S.Cb1_zero, FiveSofa.Ca1, Y1_zero, S.arm_zero, sub_zero]; ring
  have hlt : 1 < cos θ / sin θ + 𝔣 θ := by
    have e : 1 ≤ (1 + cos θ) / sin θ := by
      rw [le_div_iff₀ hs, one_mul]; linarith [sin_le_one θ]
    have e' : (1 + cos θ) / sin θ = cos θ / sin θ + 1 / sin θ := by ring
    linarith
  have hCb := S.Cb1_zero_eq
  refine width_of_four_contacts (isCompact_sofaOfArm h0 hπ _) (sofaOfArm_subset_Hstrip θ _)
    hTL hTR hVR hVL (coord_one _ _) (coord_one _ _) (coord_one _ _) (coord_one _ _) ?_ ?_
  · rw [coord_zero, coord_zero]; linarith
  · rw [coord_zero, coord_zero]; linarith

end FivePhase

/-! ## Theorem 12.4.4 -/

/-- **Theorem 12.4.4(a)** (The unique strip orientation). For `0 < θ ≤ π/2` (`G_θ = S_θ` for
`θ ≤ φ*`), `w_{π/2}(G_θ) = 1` and `w_r(G_θ) > 1` for every `r ∈ [0, π] ∖ {π/2}`. -/
theorem thm1244a {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    width (G θ) (π / 2) = 1 ∧ ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width (G θ) r := by
  rcases le_or_gt θ φStar with hφ | hφ
  · rw [G_of_le hφ]; exact thm1244a_onePhase h0 hφ
  · rw [G_of_lt hφ]
    exact thm1244a_fivePhase hφ h1 (fivePhaseSpec_fivePhaseConstants acuteParameters hφ h1)

/-- The rotation `R_ψ` maps the vertical projection to the projection on `(−sin ψ, cos ψ)`. -/
theorem inner_rotation_sub (ψ : ℝ) (a b : ℝ²) :
    ⟪EuclideanGeometry.o.rotation (ψ : Real.Angle) a - EuclideanGeometry.o.rotation (ψ : Real.Angle) b, !₂[-sin ψ, cos ψ]⟫ =
      a 1 - b 1 := by
  have ea : a = !₂[a 0, a 1] := ext_two (by simp) (by simp)
  have eb : b = !₂[b 0, b 1] := ext_two (by simp) (by simp)
  rw [ea, eb, rotation_apply_coord, rotation_apply_coord, inner_eq]
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have := sin_sq_add_cos_sq ψ
  linear_combination (a 1 - b 1) * this

/-- **Lemma 3.4.2**, rotation form: if `R_ψ S + v = Z` with `S ⊆ {0 ≤ y ≤ 1}`, and `Z` has
width `> 1` in every non-vertical direction, then `ψ ∈ πℤ`. -/
theorem rotation_mem_piZ {Z S : Set ℝ²} (hZ : IsCompact Z) (hne : Z.Nonempty)
    (hW : ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r) (hS : S ⊆ Hstrip) (ψ : ℝ) (v : ℝ²)
    (hg : (fun p => EuclideanGeometry.o.rotation (ψ : Real.Angle) p + v) '' S = Z) : ∃ n : ℤ, ψ = n * π := by
  set w : ℝ² := !₂[-sin ψ, cos ψ]
  have hw : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [w, Real.norm_eq_abs, sq_abs, neg_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sin_sq_add_cos_sq, Real.sqrt_one]
  have hZw : ∀ p ∈ Z, ∀ q ∈ Z, ⟪p - q, w⟫ ≤ 1 := by
    rw [← hg]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [show EuclideanGeometry.o.rotation (ψ : Real.Angle) a + v - (EuclideanGeometry.o.rotation (ψ : Real.Angle) b + v) =
      EuclideanGeometry.o.rotation (ψ : Real.Angle) a - EuclideanGeometry.o.rotation (ψ : Real.Angle) b by abel, inner_rotation_sub]
    have h1 := hS ha
    have h2 := hS hb
    simp only [Hstrip, mem_ofPred_eq] at h1 h2
    linarith [h1.2, h2.1]
  obtain ⟨r, hr, hr'⟩ := exists_u_eq_of_norm_eq_one hw
  have hrv : r = π / 2 := by
    by_contra hne'
    obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_width_iff hZ hne r).1 (hW r hr hne')
    rcases hr' with h | h
    · rw [← h] at hpq; linarith [hZw p hp q hq]
    · rw [← h, inner_neg_right, ← inner_neg_left, neg_sub] at hpq; linarith [hZw q hq p hp]
  subst hrv
  have hsin : sin ψ = 0 := by
    rcases hr' with h | h
    · have := congrArg (· 0) h
      simp only [w, u_pi_div_two, PiLp.toLp_apply, Matrix.cons_val_zero] at this
      linarith
    · have := congrArg (· 0) h
      simp only [w, u_pi_div_two, PiLp.neg_apply, PiLp.toLp_apply, Matrix.cons_val_zero] at this
      linarith
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
  exact ⟨n, hn.symm⟩

/-- **Theorem 12.4.4(b)** (The unique strip orientation). Let `0 < θ ≤ π/2`. If `S` is a moving
sofa and `g(p) = R_ψ p + v` is a rigid motion with `g(S) = G_θ`, then `ψ ∈ πℤ`. In particular,
if `|ψ| < π`, then `S = G_θ − v` is a translate of `G_θ`. -/
theorem thm1244b {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π / 2) {S : Set ℝ²}
    (hS : ∃ m, IsMovingSofa θ S m) (ψ : ℝ) (v : ℝ²)
    (hg : (fun p => EuclideanGeometry.o.rotation (ψ : Real.Angle) p + v) '' S = G θ) :
    (∃ n : ℤ, ψ = n * π) ∧ (|ψ| < π → S = (fun p => p - v) '' G θ) := by
  have hπ : θ < π := by linarith [pi_pos]
  obtain ⟨m, hm⟩ := hS
  have hSH : S ⊆ Hstrip := fun p hp => by
    have h := hm.initial hp
    rw [mem_firstArm] at h
    exact ⟨h.2.1, h.2.2⟩
  have hGc : IsCompact (G θ) := by
    unfold G; split_ifs
    · exact isCompact_sofaOfArm h0 hπ _
    · exact isCompact_sofaOfArm h0 hπ _
  have hGn : (G θ).Nonempty := by
    rw [← hg]; exact hm.isConnected.nonempty.image _
  obtain ⟨n, hn⟩ := rotation_mem_piZ hGc hGn (thm1244a h0 h1).2 hSH ψ v hg
  refine ⟨⟨n, hn⟩, fun hψ => ?_⟩
  have hn0 : n = 0 := by
    rw [hn, abs_mul, abs_of_pos pi_pos] at hψ
    have : |(n : ℝ)| < 1 := by
      have := (mul_lt_iff_lt_one_left pi_pos).1 hψ
      exact this
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  rw [hn0, Int.cast_zero, zero_mul] at hn
  subst hn
  rw [← hg, image_image]
  simp

end AngledSofa.Paper
