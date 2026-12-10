import SofaProof.Acute.Uniq2RegTools
import SofaProof.AcuteMono.RA.Area
import SofaProof.AcuteMono.RA.Height
import SofaProof.FiveSofa.PhiBound

/-!
# The five-phase sofa is regularly closed (Corollary 12.4.3, `φ* < θ ≤ π/2`)

For constants with `FivePhaseSpec θ φ ψ lam`, `0 < θ ≤ π/2`, and `cos (3θ/2 − φ) ≤ 0` (which holds
at every root of the matching equations, `two_mul_add_pi_le_of_root`), the five-phase sofa is
`K ∖ D_f` with `K` its cap and `D_f` the region under the niche graph `Y = sigH`
(Proposition 8.4.2(iii), `mem_niche_iff`). Proposition 8.4.2(i)–(ii) give a continuous graph
with `0 ≤ Y < 1` on `(x_L, x_R)` and the rectangle `[x_L, x_R] × [0, 1] ⊆ K`, so
`regClosed_of_graph` (Lemma 12.4.2) applies.

The only new estimate is the strict height bound `q₂(θ/2) < 1` (`Q2_mid_lt`), the strict form of
Proposition A.5.1 (`Q2_mid_le`); it makes the open graph lie below the ceiling.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory Filter Topology FivePhase Sofa

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

/-- **Proposition A.5.1**, strict form, under `cos (3θ/2 − φ) ≤ 0`: `q₂(θ/2) < 1`. -/
theorem Q2_mid_lt (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) : Q2 θ 𝔣 (θ / 2) < 1 := by
  have hs := S.hs
  have hc := S.hc
  have hψ0 : 0 < ψ := by linarith [S.φpos, S.φψ]
  have hsψ : 0 < sin ψ := sin_pos_of_pos_of_lt_pi hψ0 (by linarith [S.ψθ, S.h1, pi_pos])
  have hcosψ := cos_le_one ψ
  have hFψ := S.Fa_psi_lt_one
  have hQ := S.Q2_eq_ED2 (θ / 2)
  rw [Ga_eq, show θ - θ / 2 = θ / 2 by ring] at hQ
  have hP := S.Psi_eq
  have hI := S.integral_Uv_nonpos hφ
  have hED := S.ED2_psi_le
  have hT := mid_trig S.h0 S.h1
  have h1 : sin θ * Fa θ 𝔣 ψ * sin ψ < sin θ * sin ψ := by
    have := mul_lt_mul_of_pos_left hFψ hs
    nlinarith
  nlinarith

/-- The core stays strictly below the ceiling. -/
theorem Q2_lt_one (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) {t : ℝ} (ht : t ∈ Icc φ (θ - φ)) :
    Q2 θ 𝔣 t < 1 :=
  (S.Q2_le_mid ht).trans_lt (S.Q2_mid_lt hφ)

theorem a1_lt_a2 : Q1 θ 𝔣 (θ - φ) < Q1 θ 𝔣 φ :=
  S.Q1_strictAntiOn S.mem_φ (S.mem_core_sub ⟨S.φ_lt_θφ.le, le_rfl⟩) S.φ_lt_θφ

theorem xL_lt_a1 : ED1 θ 𝔣 0 < Q1 θ 𝔣 (θ - φ) := by
  rw [← S.ED1_psi]
  exact S.ED1_strictMonoOn ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩
    ⟨by linarith [S.φpos, S.φψ], le_rfl⟩ (by linarith [S.φpos, S.φψ])

theorem a2_lt_xR : Q1 θ 𝔣 φ < EB1 θ 𝔣 θ := by
  rw [S.match1]
  exact S.EB1_strictMonoOn ⟨le_rfl, S.θψ_le⟩ ⟨S.θψ_le, le_rfl⟩ (by linarith [S.φpos, S.φψ])

theorem xL_lt_xR : ED1 θ 𝔣 0 < EB1 θ 𝔣 θ :=
  S.xL_lt_a1.trans (S.a1_lt_a2.trans S.a2_lt_xR)

theorem σD_eq {u : ℝ} (hu : u ∈ Icc 0 ψ) : σD θ φ ψ lam (ED1 θ 𝔣 u) = u := by
  have hx : ED1 θ 𝔣 u ∈ Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ)) := by
    rw [← S.image_ED1]; exact ⟨u, hu, rfl⟩
  obtain ⟨hm, he⟩ := S.σD_spec hx
  exact S.ED1_strictMonoOn.injOn hm hu he

theorem σQ_eq {u : ℝ} (hu : u ∈ Icc φ (θ - φ)) : σQ θ φ ψ lam (Q1 θ 𝔣 u) = u := by
  have hx : Q1 θ 𝔣 u ∈ Icc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ) := by
    rw [← S.image_Q1]; exact ⟨u, hu, rfl⟩
  obtain ⟨hm, he⟩ := S.σQ_spec hx
  exact S.Q1_strictAntiOn.injOn (S.mem_core_sub hm) (S.mem_core_sub hu) he

theorem σB_eq {u : ℝ} (hu : u ∈ Icc (θ - ψ) θ) : σB θ φ ψ lam (EB1 θ 𝔣 u) = u := by
  have hx : EB1 θ 𝔣 u ∈ Icc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ) := by
    rw [← S.image_EB1]; exact ⟨u, hu, rfl⟩
  obtain ⟨hm, he⟩ := S.σB_spec hx
  exact S.EB1_strictMonoOn.injOn hm hu he

theorem sigH_xL : sigH θ φ ψ lam (ED1 θ 𝔣 0) = 0 := by
  rw [sigH, if_pos S.xL_lt_a1.le, S.σD_eq ⟨le_rfl, by linarith [S.φpos, S.φψ]⟩, S.ED2_zero]

theorem sigH_xR : sigH θ φ ψ lam (EB1 θ 𝔣 θ) = 0 := by
  rw [sigH, if_neg (not_le.2 (S.a1_lt_a2.trans S.a2_lt_xR)), if_neg (not_le.2 S.a2_lt_xR),
    S.σB_eq ⟨S.θψ_le, le_rfl⟩, S.EB2_self]

/-- `E_{B,2} ≤ q₂(φ)` on the `B`-tail, and the same for the `D`-tail. -/
theorem EB2_le_Q2 {u : ℝ} (hu : u ∈ Icc (θ - ψ) θ) : EB2 θ 𝔣 u ≤ Q2 θ 𝔣 φ := by
  rw [S.match2]; exact (S.EB2_mono hu).2

theorem sigH_lt_one (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) {x : ℝ}
    (hx : x ∈ Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)) : sigH θ φ ψ lam x < 1 := by
  have hQφ := S.Q2_lt_one hφ ⟨le_rfl, S.φ_lt_θφ.le⟩
  unfold sigH
  split_ifs with h1 h2
  · obtain ⟨hm, -⟩ := S.σD_spec ⟨hx.1, h1⟩
    rw [ED2_eq S.hf]
    exact (S.EB2_le_Q2 ⟨by linarith [hm.2], by linarith [hm.1]⟩).trans_lt hQφ
  · obtain ⟨hm, -⟩ := S.σQ_spec ⟨(not_le.mp h1).le, h2⟩
    exact S.Q2_lt_one hφ hm
  · obtain ⟨hm, -⟩ := S.σB_spec ⟨(not_le.mp h2).le, hx.2⟩
    exact (S.EB2_le_Q2 hm).trans_lt hQφ

/-- **Proposition 8.4.2(i)**: the niche graph is continuous on `[x_L, x_R]`. -/
theorem continuousOn_sigH :
    ContinuousOn (sigH θ φ ψ lam) (Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ)) := by
  have hψ : (0 : ℝ) ≤ ψ := by linarith [S.φpos, S.φψ]
  -- the three inverse abscissae
  have hD : ContinuousOn (σD θ φ ψ lam) (Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ))) := by
    rw [← S.image_ED1]
    exact Acute.continuousOn_invFunOn_image isCompact_Icc
      (continuous_ED1 S.hf).continuousOn S.ED1_strictMonoOn.injOn
  have hQ : ContinuousOn (σQ θ φ ψ lam) (Icc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ)) := by
    rw [← S.image_Q1]
    exact Acute.continuousOn_invFunOn_image isCompact_Icc
      (continuous_Q1 S.hf).continuousOn
      (S.Q1_strictAntiOn.injOn.mono fun x hx => S.mem_core_sub hx)
  have hB : ContinuousOn (σB θ φ ψ lam) (Icc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ)) := by
    rw [← S.image_EB1]
    exact Acute.continuousOn_invFunOn_image isCompact_Icc
      (continuous_EB1 S.hf).continuousOn S.EB1_strictMonoOn.injOn
  have ha1 : σD θ φ ψ lam (Q1 θ 𝔣 (θ - φ)) = ψ := by
    rw [← S.ED1_psi]; exact S.σD_eq ⟨hψ, le_rfl⟩
  have ha1' : σQ θ φ ψ lam (Q1 θ 𝔣 (θ - φ)) = θ - φ := S.σQ_eq ⟨S.φ_lt_θφ.le, le_rfl⟩
  have ha2 : σQ θ φ ψ lam (Q1 θ 𝔣 φ) = φ := S.σQ_eq ⟨le_rfl, S.φ_lt_θφ.le⟩
  have ha2' : σB θ φ ψ lam (Q1 θ 𝔣 φ) = θ - ψ := by
    rw [S.match1]; exact S.σB_eq ⟨le_rfl, S.θψ_le⟩
  have h1 : ContinuousOn (sigH θ φ ψ lam) (Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ))) :=
    ((continuous_ED2 (θ := θ) S.hf).comp_continuousOn hD).congr fun x hx => by
      simp only [sigH, if_pos hx.2, Function.comp]
  have h2 : ContinuousOn (sigH θ φ ψ lam) (Icc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ)) :=
    ((continuous_Q2 (θ := θ) S.hf).comp_continuousOn hQ).congr fun x hx => by
      rcases eq_or_lt_of_le hx.1 with e | e
      · rw [← e]
        simp only [sigH, if_pos le_rfl, Function.comp, ha1, ha1', S.ED2_psi]
      · simp only [sigH, if_neg (not_le.2 e), if_pos hx.2, Function.comp]
  have h3 : ContinuousOn (sigH θ φ ψ lam) (Icc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ)) :=
    ((continuous_EB2 (θ := θ) S.hf).comp_continuousOn hB).congr fun x hx => by
      rcases eq_or_lt_of_le hx.1 with e | e
      · rw [← e]
        simp only [sigH, if_neg (not_le.2 S.a1_lt_a2), if_pos le_rfl, Function.comp, ha2, ha2',
          S.match2]
      · simp only [sigH, if_neg (not_le.2 (S.a1_lt_a2.trans e)), if_neg (not_le.2 e),
          Function.comp]
  have e : Icc (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) = (Icc (ED1 θ 𝔣 0) (Q1 θ 𝔣 (θ - φ)) ∪
      Icc (Q1 θ 𝔣 (θ - φ)) (Q1 θ 𝔣 φ)) ∪ Icc (Q1 θ 𝔣 φ) (EB1 θ 𝔣 θ) := by
    rw [Icc_union_Icc_eq_Icc S.xL_lt_a1.le S.a1_lt_a2.le,
      Icc_union_Icc_eq_Icc (S.xL_lt_a1.trans S.a1_lt_a2).le S.a2_lt_xR.le]
  rw [e]
  exact (h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
    (isClosed_Icc.union isClosed_Icc) isClosed_Icc

/-- **Proposition 8.4.2(iii)**: `G = K ∖ D_f`. -/
theorem fivePhaseSofa_eq_graph (hH : FiveHeight θ φ ψ lam) :
    fivePhaseSofa θ φ ψ lam = cap θ 𝔣 \ {p | p 0 ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧
      0 ≤ p 1 ∧ p 1 < sigH θ φ ψ lam (p 0)} := by
  ext p
  have h := S.mem_niche_iff hH (p 0) (p 1)
  simp only [mem_Ico] at h
  rw [S.mem_sofa_iff, Set.mem_sdiff, mem_ofPred_eq]
  simp only [cap, mem_ofPred_eq]
  rw [← h]
  tauto

/-- **Proposition 8.4.2(ii)**: the open box `(x_L, x_R) × (0, 1)` lies in the cap. -/
theorem box_subset_cap :
    {p : ℝ² | p 0 ∈ Ioo (ED1 θ 𝔣 0) (EB1 θ 𝔣 θ) ∧ p 1 ∈ Ioo 0 1} ⊆ cap θ 𝔣 := by
  rintro p ⟨hx, hy⟩
  have := S.inCap_rect (x := p 0) (y := p 1) ⟨by rw [← S.ED1_zero]; exact hx.1.le,
    by rw [← S.EB1_self]; exact hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩
  exact this

/-- **Corollary 12.4.3** for the five-phase sofa: `G = cl(int G)`. -/
theorem closure_interior_fivePhaseSofa (hφ : cos (θ / 2 + (θ - φ)) ≤ 0) :
    closure (interior (fivePhaseSofa θ φ ψ lam)) = fivePhaseSofa θ φ ψ lam := by
  have hH := S.fiveHeight_of_cos hφ
  rw [S.fivePhaseSofa_eq_graph hH]
  refine Acute.regClosed_of_graph (isClosed_cap θ 𝔣) (convex_cap θ 𝔣) (fun p hp => hp.1)
    S.xL_lt_xR S.continuousOn_sigH S.sigH_xL S.sigH_xR fun x hx => ?_
  exact Acute.eventually_above_of_box S.box_subset_cap hx
    (S.sigH_nonneg hH (Ioo_subset_Icc_self hx)) (S.sigH_lt_one hφ (Ioo_subset_Icc_self hx))

end Setup

/-- **Corollary 12.4.3**, five-phase range: for `φ* < θ ≤ π/2` and constants with
`FivePhaseSpec θ φ ψ lam`, the five-phase sofa is regularly closed. -/
theorem closure_interior_fivePhaseSofa_of_spec {θ φ ψ lam : ℝ} (hθ : φStar < θ)
    (h1 : θ ≤ π / 2) (hspec : FivePhaseSpec θ φ ψ lam) :
    closure (interior (fivePhaseSofa θ φ ψ lam)) = fivePhaseSofa θ φ ψ lam := by
  have h0 : 0 < θ := φStar_pos'.trans hθ
  have S : Setup θ φ ψ lam := ⟨h0, h1, hspec⟩
  have hφ := two_mul_add_pi_le_of_root hθ h1 hspec.root
  refine S.closure_interior_fivePhaseSofa (cos_nonpos_of_pi_div_two_le_of_le (by linarith) ?_)
  linarith [S.φpos, pi_pos]

end RA

end FiveSofa

end AngledSofa
