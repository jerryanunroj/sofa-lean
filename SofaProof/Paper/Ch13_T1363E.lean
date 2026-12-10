import SofaProof.Paper.Ch13_T1363Basic
import SofaProof.Paper.Ch13_T1354Jordan
import SofaProof.Obtuse.PatternI.W2092GRegFive

/-!
# Theorem 13.6.3(e) (The five-phase family), as printed

"For every `θ ∈ (π/2, θ₂)` the conditions (P0)–(P4) of Theorem 13.5.4 hold. Hence the five-phase
set `G_θ := S` is a pattern-I moving sofa, with `G(θ) := |G_θ| = ∫₀^θ ρ_β (1 + cos t) dt`."

Here `S` is the set of Definition 13.3.4, with `N` the interior of the Jordan curve `Σ ∪ b`
(`P1335.sofaJ`). The proof applies Theorem 13.5.4 in its Jordan form
(`T1354.theorem_13_5_4_gerver_jordan`, `T1354.theorem_13_5_4_obtuse_jordan`) to the datum
`fiveBranch θ = (φ, ψ, λ)`:

* the junction equation and (R, I) from the specification's matching equation
  (`ObtuseFive.matching_iff_gen`, `moments_of_matching`); the arm of the specification is the
  Gerver-type arm `gerverArmO` for `ψ ≤ θ/2` (ODE uniqueness, `fIV_reflect_sub_gII`) and
  `obtuseTypeArm` for `ψ ≥ θ/2`; at the switch `θ₁` (`ψ = θ/2`) both, and (J_O) is (J_G) there;
* (P0), (P2), (P3), (P4) from `FiveSofa.FiveConditions` (Section 16.5, `Obtuse.Ch21.valid`);
* (P1) in the printed derivative form `cF + 1 > 0` on `[φ, θ - ψ]`, `1 + G + 2cF > 0` on
  `[θ - ψ, θ - φ]` (`P1ab_root`), from the monotonicity of `F` on `[φ, θ - φ]` and the bootstrap
  `2|c| v < 1 + u` of Lemma 16.1.2 (`Moments.MomentSetup.two_av_lt`); with (13.16)
  (Lemma 13.5.2) this is `F' > 0` off the breaks.

Finally `Gobtuse θ = S` (`Gobtuse_eq_sofaJ`): `G_θ = sofaOfArm θ f = K \ N` by the swept-niche
identity of Section 16.5.1 (`ObtuseMono.SliceHyp.sofa_eq_cap_sdiff`), and `K \ N = sofaJ` by
Proposition 13.3.5 (`P1335.JordanAssembly`).

Main result: `theorem_13_6_3_e`.
-/

noncomputable section

namespace AngledSofa.Paper.T1363E

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive AngledSofa.FiveSofa
open AngledSofa.FivePhase AngledSofa.Ch13 AngledSofa.Paper.T1363

/-- The matching equation `q(φ) = E_B(θ - ψ)` gives the moment equations (R, I) in the form of
Lemma 13.5.2, for an arm with the arm equation of phase II on `(φ, θ - ψ)`. -/
theorem moments_of_matching {θ φ ψ : ℝ} {f : ℝ → ℝ} (hs : sin θ ≠ 0) (hf : Continuous f)
    (hφψ : φ ≤ θ - ψ) (hd : ∀ t ∈ Ioo φ (θ - ψ), HasDerivAt f (armRHS θ φ ψ f t) t)
    (hM : innerCorner θ f φ = tailB θ f (θ - ψ)) :
    (∫ t in φ..(θ - ψ), (Ga θ f t - 1) * cos (t - φ) = sin θ * Fa θ f φ) ∧
      ∫ t in φ..(θ - ψ), (Ga θ f t - 1) * sin (t - φ) = 0 := by
  obtain ⟨hI, hR⟩ := (matching_iff_gen hs hφψ hf (fun t ht => by
    rw [← armRHS_mid hs f ht.1 ht.2.le]; exact hd t ht)).mp hM
  refine ⟨?_, hI⟩
  have e : sin θ * Fa θ f φ = f φ - tan (θ / 2) := by unfold Fa; field_simp
  rw [e]
  exact sub_eq_zero.mp hR

theorem not_mem_breaks {θ φ ψ t : ℝ} (hφψ : φ < ψ) (ht : t ∈ Ioo φ (θ - ψ)) :
    t ∉ breaks θ φ ψ := by
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨ht.1.ne', ht.2.ne, by linarith [ht.2]⟩


/-- **The hypotheses of Theorem 13.5.4, Gerver type**, exactly as in
`T1354.theorem_13_5_4_gerver_jordan` (besides `π/2 < θ < π` and `ψ ≤ θ/2`): `0 < φ < ψ`, the
junction (J_G), the matching equations (R, I), and (P0)–(P4) for the arm `gerverArmO` of
Definition 13.5.1; (P1) in the form printed after "By (13.16) this means". -/
def GerverHyps (θ φ ψ lam : ℝ) : Prop :=
  0 < φ ∧ φ < ψ ∧ gII θ φ lam ψ = fMid θ φ lam (θ - ψ) ∧
    (∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (gerverArmO θ φ ψ lam) φ) ∧
    (∫ t in φ..(θ - ψ), (Ga θ (gerverArmO θ φ ψ lam) t - 1) * sin (t - φ) = 0) ∧
    -- (P0)
    φ + 2 * (θ - ψ - φ) ≤ π ∧
    -- (P1)
    (∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (gerverArmO θ φ ψ lam) t + 1) ∧
    (∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (gerverArmO θ φ ψ lam) t +
      2 * cos θ * Fa θ (gerverArmO θ φ ψ lam) t) ∧
    -- (P2)
    (ψ < θ / 2 → 1 / 2 ≤ Fa θ (gerverArmO θ φ ψ lam) ψ ∧
      Fa θ (gerverArmO θ φ ψ lam) (θ / 2) < 1) ∧
    -- (P3)
    Ga θ (gerverArmO θ φ ψ lam) φ - 1 < sin θ *
      min (Ga θ (gerverArmO θ φ ψ lam) 0) (Ga θ (gerverArmO θ φ ψ lam) φ) ∧
    -- (P4)
    Ga θ (gerverArmO θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ

/-- **The hypotheses of Theorem 13.5.4, obtuse type**, exactly as in
`T1354.theorem_13_5_4_obtuse_jordan` (besides `π/2 < θ < π` and `θ/2 ≤ ψ`): `0 < φ`,
`ψ < θ - φ`, the junction (J_O), the matching equations (R, I), and (P0), (P1), (P3), (P4) for the
arm `obtuseTypeArm` ((P2) is void for `ψ ≥ θ/2`). -/
def ObtuseHyps (θ φ ψ lam : ℝ) : Prop :=
  0 < φ ∧ ψ < θ - φ ∧ junctionO θ φ ψ lam ∧
    (∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * cos (t - φ) =
      sin θ * Fa θ (obtuseTypeArm θ φ ψ lam) φ) ∧
    (∫ t in φ..(θ - ψ), (Ga θ (obtuseTypeArm θ φ ψ lam) t - 1) * sin (t - φ) = 0) ∧
    -- (P0)
    φ + 2 * (θ - ψ - φ) ≤ π ∧
    -- (P1)
    (∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t + 1) ∧
    (∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (obtuseTypeArm θ φ ψ lam) t +
      2 * cos θ * Fa θ (obtuseTypeArm θ φ ψ lam) t) ∧
    -- (P3)
    Ga θ (obtuseTypeArm θ φ ψ lam) φ - 1 < sin θ *
      min (Ga θ (obtuseTypeArm θ φ ψ lam) 0) (Ga θ (obtuseTypeArm θ φ ψ lam) φ) ∧
    -- (P4)
    Ga θ (obtuseTypeArm θ φ ψ lam) φ * max (θ - φ - π / 2) 0 ^ 2 < sin φ

/-- `GerverHyps` are the hypotheses of `theorem_13_5_4_gerver_jordan`. -/
theorem GerverHyps.jordan {θ φ ψ lam : ℝ} (h : GerverHyps θ φ ψ lam) (hθ0 : π / 2 < θ)
    (hθ1 : θ < π) (hψ : ψ ≤ θ / 2) :
    BalancedDatum θ (gerverArmO θ φ ψ lam) (armRHS θ φ ψ (gerverArmO θ φ ψ lam)) φ ψ
        (breaks θ φ ψ) ∧
      T1354.Concl θ φ ψ (gerverArmO θ φ ψ lam) ∧ T1354.SimpleArc θ φ ψ (gerverArmO θ φ ψ lam) ∧
      P1335.JordanAssembly θ φ ψ (gerverArmO θ φ ψ lam)
        (armRHS θ φ ψ (gerverArmO θ φ ψ lam)) :=
  have ⟨hφ, hφψ, hJ, hR, hI, P0, P1a, P1b, P2, P3, P4⟩ := h
  T1354.theorem_13_5_4_gerver_jordan hθ0 hθ1 hφ hφψ hψ hJ hR hI P0 P1a P1b P2 P3 P4

/-- `ObtuseHyps` are the hypotheses of `theorem_13_5_4_obtuse_jordan`. -/
theorem ObtuseHyps.jordan {θ φ ψ lam : ℝ} (h : ObtuseHyps θ φ ψ lam) (hθ0 : π / 2 < θ)
    (hθ1 : θ < π) (hψ : θ / 2 ≤ ψ) :
    BalancedDatum θ (obtuseTypeArm θ φ ψ lam) (armRHS θ φ ψ (obtuseTypeArm θ φ ψ lam)) φ ψ
        (breaks θ φ ψ) ∧
      T1354.Concl θ φ ψ (obtuseTypeArm θ φ ψ lam) ∧
      T1354.SimpleArc θ φ ψ (obtuseTypeArm θ φ ψ lam) ∧
      P1335.JordanAssembly θ φ ψ (obtuseTypeArm θ φ ψ lam)
        (armRHS θ φ ψ (obtuseTypeArm θ φ ψ lam)) :=
  have ⟨hφ, hψθ, hJ, hR, hI, P0, P1a, P1b, P3, P4⟩ := h
  T1354.theorem_13_5_4_obtuse_jordan hθ0 hθ1 hφ hψ hψθ hJ hR hI P0 P1a P1b P3 P4

section Root

variable {θ φ ψ lam : ℝ}

/-- **(P1) of Theorem 13.5.4 in derivative form at a five-phase root** on `(π/2, θ₂)`:
`cF + 1 > 0` on `[φ, θ - ψ]` and `1 + G + 2cF > 0` on `[θ - ψ, θ - φ]`. Section 16.5: `F` is
monotone on `[φ, θ - φ]` (`FiveConditions.P1`), so `F ≤ F(θ - φ) = v` there and `G = F(θ - ·) ≥ F(φ) = u`
on `[θ - ψ, θ - φ]`; the bootstrap `2|c| v < 1 + u` of Lemma 16.1.2 and `u < 1/6` conclude. -/
theorem P1ab_root (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam)) :
    (∀ t ∈ Icc φ (θ - ψ), 0 < cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t + 1) ∧
      ∀ t ∈ Icc (θ - ψ) (θ - φ), 0 < 1 + Ga θ (obtuseFivePhaseArm θ φ ψ lam) t +
        2 * cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t := by
  set f := obtuseFivePhaseArm θ φ ψ lam with hf
  have hI : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1.le, hθ.2⟩
  have hV := Obtuse.Ch21.valid θ hθ _ hc
  have hB := obtuseFiveInputs.fiveBoundsAll θ hI _ hc
  obtain ⟨d, Y₂, hS, hpw⟩ := momentSetup_of_root hI hc fun _ => T1363.L_le_root hI hc hB
  have hπ : θ < π := by linarith [θ₂_lt_two_pi_div_three, pi_pos, hθ.2]
  have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [pi_pos])
  obtain ⟨hφ0, hφψ, hψθ⟩ : 0 < φ ∧ φ < ψ ∧ ψ < θ - φ := by
    rcases hc with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
    · exact ⟨h1, h2, by linarith⟩
    · simp only at h1 h2 h3
      exact ⟨h1, by linarith, h3⟩
  have hFa : Fa θ f φ = (fI θ lam φ - tan (θ / 2)) / sin θ := by
    rw [Fa, hf, (phaseI_of_root hc).1 φ ⟨hφ0.le, le_rfl⟩]
  have hv : Ga θ f φ = Y₁a θ φ lam 0 := by
    have := hpw 0 ⟨le_rfl, hS.L_pos.le⟩
    rwa [add_zero, Moments.MomentSetup.pw_of_le hS.d_nonneg] at this
  have hav := hS.two_av_lt
  rw [← hFa, ← hv] at hav
  have hu := hV.u_lt
  have hmono := hV.P1.monotoneOn
  have hvF : Ga θ f φ = Fa θ f (θ - φ) := Ga_eq θ f φ
  have hend : θ - φ ∈ Icc φ (θ - φ) := ⟨by linarith, le_rfl⟩
  have hbeg : φ ∈ Icc φ (θ - φ) := ⟨le_rfl, by linarith⟩
  constructor
  · intro t ht
    have h1 : Fa θ f t ≤ Fa θ f (θ - φ) :=
      hmono ⟨ht.1, by linarith [ht.2]⟩ hend (by linarith [ht.2])
    have h2 : cos θ * Fa θ f (θ - φ) ≤ cos θ * Fa θ f t :=
      mul_le_mul_of_nonpos_left h1 hcos.le
    nlinarith
  · intro t ht
    have h1 : Fa θ f t ≤ Fa θ f (θ - φ) := hmono ⟨by linarith [ht.1], ht.2⟩ hend ht.2
    have h2 : cos θ * Fa θ f (θ - φ) ≤ cos θ * Fa θ f t :=
      mul_le_mul_of_nonpos_left h1 hcos.le
    have h3 : Fa θ f φ ≤ Ga θ f t := by
      rw [Ga_eq]
      exact hmono hbeg ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith [ht.2])
    nlinarith


/-- At a Gerver-type root the arm of the specification is the Gerver-type arm of
Definition 13.5.1 (`gerverArmO`), and the junction (J_G) `g_II(ψ - φ) = f_2` holds. -/
theorem gerver_arm_junction (hG : GerverTypeRoot θ φ ψ lam) :
    obtuseFivePhaseArm θ φ ψ lam = gerverArmO θ φ ψ lam ∧
      gII θ φ lam ψ = fMid θ φ lam (θ - ψ) := by
  obtain ⟨-, -, hψ, hM⟩ := hG
  have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := hM.1
  have hrefl : ∀ t, fIV θ φ ψ lam (θ - t) = gII θ φ lam t := fun t => by
    have := fIV_reflect_sub_gII θ φ ψ lam t
    rw [hJ, sub_self, mul_zero] at this
    linarith
  refine ⟨funext fun t => ?_, ?_⟩
  · simp only [obtuseFivePhaseArm, if_pos hψ, fivePhaseArm, gerverArmO]
    split_ifs
    · rfl
    · rfl
    · rw [← hrefl, sub_sub_cancel]
    · rfl
  · rw [← hrefl ψ, fIV_self]

/-- At an obtuse-type root the arm of the specification is `obtuseTypeArm`, and the junction
(J_O) holds. -/
theorem obtuse_arm_junction (hO : ObtuseTypeRoot θ φ ψ lam) :
    obtuseFivePhaseArm θ φ ψ lam = obtuseTypeArm θ φ ψ lam ∧ junctionO θ φ ψ lam := by
  refine ⟨funext fun t => ?_, hO.2.2.2.1⟩
  simp only [obtuseFivePhaseArm, if_neg (not_lt.mpr hO.2.1)]

/-- At `ψ = θ/2` (the switch `θ₁`) the obtuse-type arm is the Gerver-type arm, and (J_O) is
(J_G). -/
theorem gerver_of_obtuse_half (h0 : 0 < θ) (hπ : θ < π) (hO : ObtuseTypeRoot θ φ ψ lam)
    (hψ : ψ = θ / 2) :
    obtuseTypeArm θ φ ψ lam = gerverArmO θ φ ψ lam ∧
      gII θ φ lam ψ = fMid θ φ lam (θ - ψ) := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  refine ⟨funext fun t => ?_, ?_⟩
  · simp only [obtuseTypeArm, gerverArmO]
    split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; linarith)
  · have hJ := hO.2.2.2.1
    have hC : C₀ θ (ψ - θ / 2) = 1 := by
      rw [hψ, sub_self]; unfold C₀; split_ifs <;> simp
    have hS : S₁ θ (ψ - θ / 2) = 0 := by rw [hψ, sub_self]; simp [S₁]
    rw [hC, hS, zero_mul, add_zero, mul_one] at hJ
    have e : θ - ψ = ψ := by rw [hψ]; ring
    rw [e] at hJ ⊢
    rcases mul_eq_zero.mp hJ with h | h
    · linarith
    · exact absurd h hs


/-- The matching equation `q(φ) = E_B(θ - ψ)` at a root, for the specification's arm. -/
theorem matching_root (hc : obtuseTriple θ (φ, ψ, lam)) :
    innerCorner θ (obtuseFivePhaseArm θ φ ψ lam) φ =
      tailB θ (obtuseFivePhaseArm θ φ ψ lam) (θ - ψ) := by
  rcases hc with hG | hO
  · have e : obtuseFivePhaseArm θ φ ψ lam = fivePhaseArm θ φ ψ lam :=
      funext fun t => by simp only [obtuseFivePhaseArm, if_pos hG.2.2.1]
    rw [e]; exact hG.2.2.2.2
  · rw [(obtuse_arm_junction hO).1]; exact hO.2.2.2.2

/-- The basic order of the cuts at a root: `0 < φ < ψ < θ - φ`. -/
theorem cuts_root (hc : obtuseTriple θ (φ, ψ, lam)) : 0 < φ ∧ φ < ψ ∧ ψ < θ - φ := by
  rcases hc with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · exact ⟨h1, h2, by linarith⟩
  · simp only at h1 h2 h3
    exact ⟨h1, by linarith, h3⟩

/-- For `ψ ≤ θ/2` (Gerver type, including the switch `ψ = θ/2`) the arm is `gerverArmO` and (J_G)
holds. -/
theorem gerver_of_root (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hψ : ψ ≤ θ / 2) :
    obtuseFivePhaseArm θ φ ψ lam = gerverArmO θ φ ψ lam ∧
      gII θ φ lam ψ = fMid θ φ lam (θ - ψ) := by
  have hπ : θ < π := by linarith [θ₂_lt_two_pi_div_three, pi_pos, hθ.2]
  have h0 : 0 < θ := by linarith [pi_pos, hθ.1]
  rcases hc with hG | hO
  · exact gerver_arm_junction hG
  · have e : ψ = θ / 2 := le_antisymm hψ hO.2.1
    rw [(obtuse_arm_junction hO).1]
    exact gerver_of_obtuse_half h0 hπ hO e

/-- For `θ/2 ≤ ψ` (obtuse type, including the switch) the arm is `obtuseTypeArm` and (J_O)
holds. -/
theorem obtuse_of_root (hc : obtuseTriple θ (φ, ψ, lam)) (hψ : θ / 2 ≤ ψ) :
    ObtuseTypeRoot θ φ ψ lam := by
  rcases hc with hG | hO
  · exact absurd hG.2.2.1 (not_lt.mpr hψ)
  · exact hO

/-- **The hypotheses of Theorem 13.5.4, Gerver type** (`theorem_13_5_4_gerver_jordan`), at a
five-phase root on `(π/2, θ₂)` with `ψ ≤ θ/2`. -/
theorem gerver_hyps (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hψ : ψ ≤ θ / 2) : GerverHyps θ φ ψ lam := by
  have hπ : θ < π := by linarith [θ₂_lt_two_pi_div_three, pi_pos, hθ.2]
  have h0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  obtain ⟨hφ, hφψ, hψθ⟩ := cuts_root hc
  obtain ⟨harm, hJ⟩ := gerver_of_root hθ hc hψ
  have hV := Obtuse.Ch21.valid θ hθ _ hc
  obtain ⟨P1a, P1b⟩ := P1ab_root hθ hc
  have hM := matching_root hc
  obtain ⟨P0, -, P2a, P2b, P3, P4, -⟩ := hV
  rw [harm] at P2a P2b P3 P4 P1a P1b hM
  obtain ⟨hR, hI⟩ := moments_of_matching hs
    (continuous_gerverArmO (θ := θ) (lam := lam) (by linarith) (by linarith) hJ) (by linarith)
    (fun t ht => hasDerivAt_gerverArmO hs hφψ hψ (not_mem_breaks hφψ ht)) hM
  exact ⟨hφ, hφψ, hJ, hR, hI, P0, P1a, P1b, fun _ => ⟨P2a, P2b⟩, P3, P4⟩

/-- **The hypotheses of Theorem 13.5.4, obtuse type** (`theorem_13_5_4_obtuse_jordan`), at a
five-phase root on `(π/2, θ₂)` with `θ/2 ≤ ψ`. -/
theorem obtuse_hyps (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hψ : θ / 2 ≤ ψ) : ObtuseHyps θ φ ψ lam := by
  have hπ : θ < π := by linarith [θ₂_lt_two_pi_div_three, pi_pos, hθ.2]
  have h0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  obtain ⟨hφ, hφψ, hψθ⟩ := cuts_root hc
  have hO := obtuse_of_root hc hψ
  obtain ⟨harm, hJ⟩ := obtuse_arm_junction hO
  have hV := Obtuse.Ch21.valid θ hθ _ hc
  obtain ⟨P1a, P1b⟩ := P1ab_root hθ hc
  have hM := matching_root hc
  obtain ⟨P0, -, P2a, P2b, P3, P4, -⟩ := hV
  rw [harm] at P2a P2b P3 P4 P1a P1b hM
  have hT : φ < θ - ψ := by linarith
  obtain ⟨hR, hI⟩ := moments_of_matching hs
    (continuous_obtuseTypeArm hθ.1.le hπ hφ.le hψ hT.le hJ) hT.le
    (fun t ht => hasDerivAt_obtuseTypeArm_ode hθ.1.le hπ hφ hψ hT hJ (not_mem_breaks hφψ ht)) hM
  exact ⟨hφ, hψθ, hJ, hR, hI, P0, P1a, P1b, P3, P4⟩


/-- **Theorem 13.5.4 applied at a five-phase root on `(π/2, θ₂)`**, in the type that applies
(Gerver type if `ψ ≤ θ/2`, obtuse type if `θ/2 ≤ ψ`), for the specification's arm `f`:
(13.16) with `F' > 0` off the breaks, and the conclusion of `theorem_13_5_4_gerver_jordan` /
`theorem_13_5_4_obtuse_jordan` (balanced datum, `Concl`, (N1) simplicity, and the set `S` of
Definition 13.3.4, with `N` the interior of the Jordan curve `Σ ∪ b`, is a pattern-I moving sofa
of area `∫₀^θ ρ_β (1 + cos t) dt`). -/
theorem jordan_root (hθ : θ ∈ Ioo (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam)) :
    (∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ (obtuseFivePhaseArm θ φ ψ lam))
        ((cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t + 1) / sin θ) t ∧
      0 < (cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t + 1) / sin θ) ∧
    (∀ t ∈ Ioo (θ - ψ) (θ - φ), HasDerivAt (Fa θ (obtuseFivePhaseArm θ φ ψ lam))
        (((1 + Ga θ (obtuseFivePhaseArm θ φ ψ lam) t) / 2 +
          cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t) / sin θ) t ∧
      0 < ((1 + Ga θ (obtuseFivePhaseArm θ φ ψ lam) t) / 2 +
          cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t) / sin θ) ∧
    BalancedDatum θ (obtuseFivePhaseArm θ φ ψ lam)
        (armRHS θ φ ψ (obtuseFivePhaseArm θ φ ψ lam)) φ ψ (breaks θ φ ψ) ∧
      T1354.Concl θ φ ψ (obtuseFivePhaseArm θ φ ψ lam) ∧
      T1354.SimpleArc θ φ ψ (obtuseFivePhaseArm θ φ ψ lam) ∧
      P1335.JordanAssembly θ φ ψ (obtuseFivePhaseArm θ φ ψ lam)
        (armRHS θ φ ψ (obtuseFivePhaseArm θ φ ψ lam)) := by
  have hπ : θ < π := by linarith [θ₂_lt_two_pi_div_three, pi_pos, hθ.2]
  have h0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  obtain ⟨P1a, P1b⟩ := P1ab_root hθ hc
  have pos1 : ∀ t ∈ Ioo φ (θ - ψ),
      0 < (cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t + 1) / sin θ := fun t ht =>
    div_pos (P1a t (Ioo_subset_Icc_self ht)) hs
  have pos2 : ∀ t ∈ Ioo (θ - ψ) (θ - φ),
      0 < ((1 + Ga θ (obtuseFivePhaseArm θ φ ψ lam) t) / 2 +
          cos θ * Fa θ (obtuseFivePhaseArm θ φ ψ lam) t) / sin θ := fun t ht => by
    have := P1b t (Ioo_subset_Icc_self ht)
    exact div_pos (by linarith) hs
  rcases le_total ψ (θ / 2) with hψ | hψ
  · obtain ⟨harm, -⟩ := gerver_of_root hθ hc hψ
    have H := gerver_hyps hθ hc hψ
    have J := H.jordan hθ.1 hπ hψ
    obtain ⟨hφ, hφψ, hJ, hR, hI, -⟩ := H
    obtain ⟨-, -, d2, d4⟩ := lemma_13_5_2_gerver h0 hπ hφ hφψ hψ hJ hR hI
    rw [harm] at pos1 pos2 ⊢
    exact ⟨fun t ht => ⟨d2 t ht, pos1 t ht⟩, fun t ht => ⟨d4 t ht, pos2 t ht⟩, J⟩
  · obtain ⟨harm, -⟩ := obtuse_arm_junction (obtuse_of_root hc hψ)
    have H := obtuse_hyps hθ hc hψ
    have J := H.jordan hθ.1 hπ hψ
    obtain ⟨hφ, hψθ, hJ, hR, hI, -⟩ := H
    obtain ⟨-, -, d2, d4⟩ := lemma_13_5_2_obtuse hθ.1 hπ hφ hψ (by linarith) hJ hR hI
    rw [harm] at pos1 pos2 ⊢
    exact ⟨fun t ht => ⟨d2 t ht, pos1 t ht⟩, fun t ht => ⟨d4 t ht, pos2 t ht⟩, J⟩

end Root

/-- `G_θ` of the specification is the set `S` of Definition 13.3.4 (with `N` the interior of the
Jordan curve `Σ ∪ b`) for the five-phase datum, on `(π/2, θ₂)`: `G_θ = sofaOfArm θ f = K \ N`
(Section 16.5.1, `ObtuseMono.SliceHyp.sofa_eq_cap_sdiff`), and `K \ N = sofaJ` by
Proposition 13.3.5 (`P1335.JordanAssembly`). -/
theorem Gobtuse_eq_sofaJ {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    Gobtuse θ = P1335.sofaJ θ (fiveBranch θ).1 (fiveBranch θ).2.1
      (obtuseFivePhaseArm θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2) := by
  have hI : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1.le, hθ.2⟩
  have JA := (jordan_root (φ := (obtuseFivePhaseConstants θ).1)
    (ψ := (obtuseFivePhaseConstants θ).2.1) (lam := (obtuseFivePhaseConstants θ).2.2) hθ
    (T1363.root_of hI)).2.2.2.2.2
  obtain ⟨a, b, D⟩ := Obtuse.Ch21.sigma θ hθ.1 hθ.2
  have S := ObtuseMono.sliceHyp_branch Obtuse.Ch21.po Obtuse.Ch21.valid hθ D
  rw [T1363.fiveBranch_of_lt hθ.2, ObtuseMono.Gobtuse_eq_armO hθ.2, S.sofa_eq_cap_sdiff]
  exact JA.2.2.2.2.1.symm


/-- On `(π/2, θ₂)` the type of the five-phase datum is decided by `θ₁` (Theorem 13.6.3(c)):
`ψ ≤ θ/2 ↔ θ ≤ θ₁` and `θ/2 ≤ ψ ↔ θ₁ ≤ θ`. -/
theorem type_iff {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    ((fiveBranch θ).2.1 ≤ θ / 2 ↔ θ ≤ θ₁) ∧ (θ / 2 ≤ (fiveBranch θ).2.1 ↔ θ₁ ≤ θ) := by
  obtain ⟨-, -, hc1, hc0, hc2, -, -, -⟩ := clause_c
  rcases lt_trichotomy θ θ₁ with h | rfl | h
  · have := hc1 θ ⟨hθ.1.le, h⟩
    exact ⟨⟨fun _ => h.le, fun _ => by linarith⟩, ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
  · exact ⟨⟨fun _ => le_rfl, fun _ => by linarith⟩, ⟨fun _ => le_rfl, fun _ => by linarith⟩⟩
  · have := hc2 θ ⟨h, hθ.2.le⟩
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, ⟨fun _ => h.le, fun _ => by linarith⟩⟩

/-- **Theorem 13.6.3(e)** (The five-phase family), as printed: for every `θ ∈ (π/2, θ₂)`, with
`(φ, ψ, λ) = fiveBranch θ` and `f` the five-phase arm,

* the conditions (P0)–(P4) of Theorem 13.5.4 hold, together with its other hypotheses (the
  junction equation and (R, I)), in exactly the form of `T1354.theorem_13_5_4_gerver_jordan`
  (Gerver type, `θ ≤ θ₁`, where `f = gerverArmO`) and of `T1354.theorem_13_5_4_obtuse_jordan`
  (obtuse type, `θ ≥ θ₁`, where `f = obtuseTypeArm`); at the switch `θ₁` both apply;
* (P1) as `F' > 0`: on the open pieces `(φ, θ - ψ)` and `(θ - ψ, θ - φ)`, `F` has the derivative
  (13.16) and it is positive (the closed-interval forms `cF + 1 > 0`, `1 + G + 2cF > 0` are in
  `GerverHyps`/`ObtuseHyps`);
* hence (Theorem 13.5.4) the datum is balanced, the conclusions `Concl` and (N1) hold, and the set
  `S` of Definition 13.3.4 (`P1335.sofaJ`, with `N` the interior of the Jordan curve `Σ ∪ b`) is a
  pattern-I moving sofa with `|S| = ∫₀^θ ρ_β (1 + cos t) dt` (`P1335.JordanAssembly`);
* `G_θ := S`: the specification's `Gobtuse θ` is this set `S`.

The angle range is the printed one; nothing is assumed. -/
theorem theorem_13_6_3_e {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    let φ := (fiveBranch θ).1
    let ψ := (fiveBranch θ).2.1
    let lam := (fiveBranch θ).2.2
    let f := obtuseFivePhaseArm θ φ ψ lam
    -- the type, by Theorem 13.6.3(c)
    (ψ ≤ θ / 2 ↔ θ ≤ θ₁) ∧ (θ / 2 ≤ ψ ↔ θ₁ ≤ θ) ∧
    -- the hypotheses of Theorem 13.5.4, including (P0)–(P4)
    (θ ≤ θ₁ → f = gerverArmO θ φ ψ lam ∧ GerverHyps θ φ ψ lam) ∧
    (θ₁ ≤ θ → f = obtuseTypeArm θ φ ψ lam ∧ ObtuseHyps θ φ ψ lam) ∧
    -- (P1): `F' > 0` off the breaks, with (13.16)
    (∀ t ∈ Ioo φ (θ - ψ), HasDerivAt (Fa θ f) ((cos θ * Fa θ f t + 1) / sin θ) t ∧
      0 < (cos θ * Fa θ f t + 1) / sin θ) ∧
    (∀ t ∈ Ioo (θ - ψ) (θ - φ),
      HasDerivAt (Fa θ f) (((1 + Ga θ f t) / 2 + cos θ * Fa θ f t) / sin θ) t ∧
      0 < ((1 + Ga θ f t) / 2 + cos θ * Fa θ f t) / sin θ) ∧
    -- the conclusion of Theorem 13.5.4: `S` is a pattern-I moving sofa, with its area
    BalancedDatum θ f (armRHS θ φ ψ f) φ ψ (breaks θ φ ψ) ∧
    T1354.Concl θ φ ψ f ∧ T1354.SimpleArc θ φ ψ f ∧
    P1335.JordanAssembly θ φ ψ f (armRHS θ φ ψ f) ∧
    -- `G_θ := S`
    Gobtuse θ = P1335.sofaJ θ φ ψ f := by
  intro φ ψ lam f
  have hI : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1.le, hθ.2⟩
  have hc : obtuseTriple θ (φ, ψ, lam) := by
    simp only [φ, ψ, lam, fiveBranch_of_lt hθ.2]; exact root_of hI
  obtain ⟨t1, t2⟩ := type_iff hθ
  have J := jordan_root hθ hc
  refine ⟨t1, t2, fun h => ⟨(gerver_of_root hθ hc (t1.mpr h)).1, gerver_hyps hθ hc (t1.mpr h)⟩,
    fun h => ⟨(obtuse_arm_junction (obtuse_of_root hc (t2.mpr h))).1,
      obtuse_hyps hθ hc (t2.mpr h)⟩, J.1, J.2.1, J.2.2.1, J.2.2.2.1, J.2.2.2.2.1, J.2.2.2.2.2,
    Gobtuse_eq_sofaJ hθ⟩

end AngledSofa.Paper.T1363E
