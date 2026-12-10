import SofaProof.Paper.Ch13_T1363C1
import SofaProof.Paper.Ch16_L1612
import SofaProof.FiveSofa.MomentsBridge
import SofaProof.FiveSofa.MomentsLength
import SofaProof.FiveSofa.GapMain
import SofaProof.FiveSofa.ObtuseMoves
import SofaProof.ObtuseMono.AreaFormula
import SofaProof.ObtuseFive.Theta2None1
import SofaProof.RightAngle.Bridge

/-!
# Theorem 13.6.3 (a), (b), (c), (e): bounds, Gerver's sofa, the switch, validity

All statements are about the map `fiveBranch` of `Ch13_T1363C1.lean` (in the order `(φ, ψ, λ)`;
`L = θ - ψ - φ`).

* (a) uniqueness on the full domain (`clause_a_unique`); the bounds `0 < L < θ₂/2`,
  `L_G < θ₂/2`, `0 < φ < 1/4`, `2 ≤ λ < 11/4` (`clause_a_bounds`, `LG_lt`); the Jacobians
  (`clause_a_jacobian`).
* (b) at `π/2` the datum is Gerver's (`clause_b`).
* (c) the sign of `ψ - θ/2` (`clause_c`).
* (e) (P0)–(P4), the moving sofa and the area (`clause_e`).

The bound `φ < 1/4` is the phase bound `Φ ≤ (k + p)/2 < 1/4` of Lemma 16.1.2
(`Paper.L1612.lemma_16_1_2`) at the root, as in the paper ("the bounds in part (a) are consequences
of the matching equations", Remark 13.6.4): the root solves the moment equations at its prescribed
lengths (`FiveSofa.momentSetup_of_root`), and its phase angle `φ` solves the phase equations
(16.4) (`Obtuse.PatternI.phaseA1955`, `phaseB1955`).
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology MeasureTheory AngledSofa.ObtuseFive AngledSofa.FiveSofa

local notation "E3" => ℝ × ℝ × ℝ

/-! ## (a): uniqueness -/

/-- **Theorem 13.6.3(a), uniqueness**: for `π/2 ≤ θ < θ₂` the datum `fiveBranch θ` is the
unique five-phase root, of either type, on the full domain. (A root of Gerver type has
`0 < φ < ψ < θ/2`, one of obtuse type `0 < φ`, `θ/2 ≤ ψ < θ - φ`; together they cover
`0 < φ < ψ < θ - φ`, `λ ∈ ℝ`, each with its own junction equation.) -/
theorem clause_a_unique {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    obtuseTriple θ (fiveBranch θ) ∧ ∀ c : E3, obtuseTriple θ c → c = fiveBranch θ := by
  rw [fiveBranch_of_lt hθ.2]
  exact ⟨root_of hθ, fun c hc => (obtuseFiveInputs.unique θ hθ).unique hc (root_of hθ)⟩

/-! ## (a): the bounds -/

theorem fiveBounds_root {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    FiveBounds θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
      (obtuseFivePhaseConstants θ).2.2 :=
  obtuseFiveInputs.fiveBoundsAll θ hθ _ (root_of hθ)

/-- `L ≤ H_max = θ₂/2` at a root (Gerver order: `FiveBounds.L_le`; obtuse order:
`L ≤ θ/2 - φ`). -/
theorem L_le_root {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hB : FiveBounds θ φ ψ lam) : θ - ψ - φ ≤ θ₂ / 2 := by
  rcases hc with hG | hO
  · exact hB.L_le hG.2.2.1
  · exact (length_lt_of_obtuse hθ hO).le

/-- `0 < L` at a root. -/
theorem L_pos_root {θ φ ψ lam : ℝ} (hc : obtuseTriple θ (φ, ψ, lam)) : 0 < θ - ψ - φ := by
  rcases hc with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · simp only at h1 h2 h3; linarith
  · simp only at h1 h2 h3; linarith

/-- `L < H_max = θ₂/2` at a root (Gerver order: `L ≤ θ₂/2` and the gap `L ≠ θ₂/2`,
`FiveSofa.gerverLengthGap`; obtuse order: `L ≤ θ/2 - φ`). -/
theorem L_lt_root {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) (hc : obtuseTriple θ (φ, ψ, lam))
    (hB : FiveBounds θ φ ψ lam) : θ - ψ - φ < θ₂ / 2 := by
  rcases hc with hG | hO
  · exact lt_of_le_of_ne (hB.L_le hG.2.2.1) (gerverLengthGap θ hθ _ _ _ hG)
  · exact length_lt_of_obtuse hθ hO

/-- **`φ < 1/4` at a root** (Lemma 16.1.2, phase part: `Φ ≤ (k + p)/2 < 1/4`). -/
theorem phi_lt_quarter_root {θ φ ψ lam : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂)
    (hc : obtuseTriple θ (φ, ψ, lam)) (hB : FiveBounds θ φ ψ lam) : φ < 1 / 4 := by
  obtain ⟨hs, -, -, -, hπ, -⟩ := trig_facts hθ
  have hθ0 : 0 < θ := by linarith [hθ.1, pi_pos]
  have hφ0 : 0 < φ := by rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hφ2 : φ < θ / 2 := by
    rcases hc with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩
    · simp only at h1 h2; linarith
    · simp only at h1 h2; linarith
  have hL := L_le_root hθ hc hB
  obtain ⟨d, Y₂, S, -⟩ := momentSetup_of_root hθ hc fun _ => hL
  have hm : L1611.MomentSol (-cos θ) (sin θ) (θ - ψ - φ) d ((fI θ lam φ - tan (θ / 2)) / sin θ)
      (Xa θ φ lam) (Y₁a θ φ lam) Y₂ :=
    { X_zero := S.X_zero, hX := S.hX, hY₁ := S.hY₁, hY₂ := S.hY₂, junction := S.junction,
      sine := S.sine, cosine := S.cosine }
  have h := L1612.lemma_16_1_2 hθ.1 hθ.2.le S.L_pos hL S.d_nonneg S.d_le hm
  have hτ := tan_half_mul_sin_eq hθ0 hπ
  have E1 := Obtuse.PatternI.phaseA1955 (lam := lam) (φ := φ) hs.ne' hτ
  have E2 := Obtuse.PatternI.phaseB1955 (lam := lam) (φ := φ) hs.ne' hτ
  have hP : L1612.PhaseEq (-cos θ) (sin θ) ((fI θ lam φ - tan (θ / 2)) / sin θ)
      (Y₁a θ φ lam 0) φ lam := by
    have hA : L1612.phaseA (-cos θ) (sin θ) ((fI θ lam φ - tan (θ / 2)) / sin θ) =
        sin θ * lam * sin φ + cos φ / 2 := by
      rw [← E1, L1612.phaseA]; ring
    have hB' : L1612.phaseB (-cos θ) (sin θ) ((fI θ lam φ - tan (θ / 2)) / sin θ)
        (Y₁a θ φ lam 0) = sin θ * lam * cos φ - sin φ / 2 := by
      rw [← E2, L1612.phaseB, Y₁a_zero]; ring
    refine ⟨hφ0.le, by linarith [pi_pos], ?_, ?_⟩
    · rw [hA, hB']
      have := sin_sq_add_cos_sq φ
      linear_combination this / 2
    · rw [hA, hB']
      have := sin_sq_add_cos_sq φ
      linear_combination (-(sin θ * lam)) * this
  obtain ⟨-, -, -, -, h5, h6, -⟩ := h.2.2.2.2.2.2.2.2 φ lam hP
  linarith

/-- **Theorem 13.6.3(a), the bounds**: for `π/2 ≤ θ < θ₂`, with `(φ, ψ, λ) = fiveBranch θ` and
`L = θ - ψ - φ`: `0 < L < θ₂/2`, `0 < φ < 1/4` and `2 ≤ λ < 11/4`.

Departure: the printed chain `L ≤ L_G` is not included here; see `clause_a_LG` for
`L_G < θ₂/2`. -/
theorem clause_a_bounds {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    0 < θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 ∧
      θ - (fiveBranch θ).2.1 - (fiveBranch θ).1 < θ₂ / 2 ∧
      0 < (fiveBranch θ).1 ∧ (fiveBranch θ).1 < 1 / 4 ∧
      2 ≤ (fiveBranch θ).2.2 ∧ (fiveBranch θ).2.2 < 11 / 4 := by
  rw [fiveBranch_of_lt hθ.2]
  have hc := root_of hθ
  have hB := fiveBounds_root hθ
  have hφ0 : 0 < (obtuseFivePhaseConstants θ).1 := by
    rcases hc with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  exact ⟨L_pos_root hc, L_lt_root hθ hc hB, hφ0, phi_lt_quarter_root hθ hc hB, hB.lam_ge,
    hB.lam_lt⟩

/-- `L_G = L(π/2)`, the matching length of Gerver's sofa. -/
def LG : ℝ := π / 2 - (fiveBranch (π / 2)).2.1 - (fiveBranch (π / 2)).1

theorem pi_div_two_mem : π / 2 ∈ Ico (π / 2) θ₂ := ⟨le_rfl, pi_div_two_lt_θ₁.trans θ₁_lt_θ₂⟩

/-- **Theorem 13.6.3(a)**: `0 < L_G < θ₂/2`. -/
theorem clause_a_LG : 0 < LG ∧ LG < θ₂ / 2 :=
  ⟨(clause_a_bounds pi_div_two_mem).1, (clause_a_bounds pi_div_two_mem).2.1⟩

/-! ## (a): the Jacobians -/

/-- **Theorem 13.6.3(a), the Jacobians**: the partial Jacobian in `(φ, ψ, λ)` of the applicable
system is invertible: of the Gerver system `PhiG` on `[π/2, θ₁)` (Lemma 16.4.2), of the obtuse
system `PhiO` on `(θ₁, θ₂)` (Section 16.4.1), and of both at the switch `θ₁`. Both systems vanish
at the root in their range (and both at `θ₁`). -/
theorem clause_a_jacobian :
    (∀ θ ∈ Ico (π / 2) θ₁, PhiG (θ, fiveBranch θ) = 0 ∧
      LinearMap.det (partialC PhiG (θ, fiveBranch θ) : E3 →ₗ[ℝ] E3) ≠ 0) ∧
    (∀ θ ∈ Ioo θ₁ θ₂, PhiO (θ, fiveBranch θ) = 0 ∧
      LinearMap.det (partialC PhiO (θ, fiveBranch θ) : E3 →ₗ[ℝ] E3) ≠ 0) ∧
    (PhiG (θ₁, fiveBranch θ₁) = 0 ∧ PhiO (θ₁, fiveBranch θ₁) = 0 ∧
      LinearMap.det (partialC PhiG (θ₁, fiveBranch θ₁) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
      LinearMap.det (partialC PhiO (θ₁, fiveBranch θ₁) : E3 →ₗ[ℝ] E3) ≠ 0) := by
  refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, ?_⟩
  · have hI : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1, hθ.2.trans θ₁_lt_θ₂⟩
    have hr := gerverRoot_of hθ
    rw [fiveBranch_of_lt hI.2]
    refine ⟨?_, gerverSimple θ hI _ hr⟩
    exact (obtuseTriple_iff_G hI ⟨hr.1, hr.2.1, hr.2.2.1⟩).mp (root_of hI)
  · have hI : θ ∈ Ico (π / 2) θ₂ := ⟨pi_div_two_lt_θ₁.le.trans hθ.1.le, hθ.2⟩
    have hr := obtuseRoot_of ⟨hθ.1.le, hθ.2.le⟩ hθ.2
    rw [fiveBranch_of_lt hI.2]
    exact ⟨phiO_of_root hI hr, obtuseSimple θ hI _ hr (Obtuse.Ch21.po.after θ hθ)⟩
  · rw [fiveBranch_of_lt θ₁_lt_θ₂]
    exact ⟨phiG_p₁, phiO_p₁, interface_dets.1, interface_dets.2⟩

/-! ## (b): Gerver's sofa -/

/-- **Theorem 13.6.3(b)**: at `θ = π/2` the datum gives Gerver's sofa. It is the right-angle
five-phase datum of the specification (`fivePhaseConstants (π/2)`) and solves
`FivePhaseSpec (π/2)`; its five-phase sofa is `G (π/2)`, which is Gerver's sofa
`GerverFormula.sofa` of the specification and sofa-formal's `MovingSofa.gerversSofa`; the
initial arm values and cuts `(A, B, φ, ψ) = (f(0) - 1, g(0) - 1, φ, ψ)` are Gerver's constants
`MovingSofa.GerversSofa.A, B, φ, θ`; it is a moving sofa and its area is `μ(π/2)` (Baek's
theorem). -/
theorem clause_b :
    fiveBranch (π / 2) = fivePhaseConstants (π / 2) ∧
    FivePhaseSpec (π / 2) (fiveBranch (π / 2)).1 (fiveBranch (π / 2)).2.1
      (fiveBranch (π / 2)).2.2 ∧
    obtuseFivePhaseSofa (π / 2) (fiveBranch (π / 2)).1 (fiveBranch (π / 2)).2.1
      (fiveBranch (π / 2)).2.2 = G (π / 2) ∧
    G (π / 2) = GerverFormula.sofa ∧ GerverFormula.sofa = MovingSofa.gerversSofa ∧
    (fI (π / 2) (fiveBranch (π / 2)).2.2 (fiveBranch (π / 2)).1 - 1,
      gI (π / 2) (fiveBranch (π / 2)).2.2 (fiveBranch (π / 2)).1 - 1,
      (fiveBranch (π / 2)).1, (fiveBranch (π / 2)).2.1) =
      (MovingSofa.GerversSofa.A, MovingSofa.GerversSofa.B, MovingSofa.GerversSofa.φ,
        MovingSofa.GerversSofa.θ) ∧
    (∃ m, IsMovingSofa (π / 2) (G (π / 2)) m) ∧ sofaConstant (π / 2) = volume (G (π / 2)) := by
  have e : fiveBranch (π / 2) = fivePhaseConstants (π / 2) := by
    rw [fiveBranch_of_lt pi_div_two_mem.2]; exact Obtuse.Ch21.po.branch.2.1
  have hφ := φStar_lt_pi_div_two acuteParameters
  have hS : FivePhaseSpec (π / 2) (fiveBranch (π / 2)).1 (fiveBranch (π / 2)).2.1
      (fiveBranch (π / 2)).2.2 := by
    rw [e]
    exact fivePhaseSpec_fivePhaseConstants acuteParameters hφ le_rfl
  have hsofa : obtuseFivePhaseSofa (π / 2) (fiveBranch (π / 2)).1 (fiveBranch (π / 2)).2.1
      (fiveBranch (π / 2)).2.2 = G (π / 2) := by
    rw [G, if_neg (not_le.mpr hφ), ← e, obtuseFivePhaseSofa, fivePhaseSofa]
    congr 1
    funext t
    rw [obtuseFivePhaseArm, if_pos hS.2.2.1]
  have hGF : G (π / 2) = GerverFormula.sofa :=
    Bridge.G_eq_gerverFormula acuteParameters AngledSofa.gerverParameters
  have hab : GerverFormula.tupleSpec
      (fI (π / 2) (fiveBranch (π / 2)).2.2 (fiveBranch (π / 2)).1 - 1,
        gI (π / 2) (fiveBranch (π / 2)).2.2 (fiveBranch (π / 2)).1 - 1,
        (fiveBranch (π / 2)).1, (fiveBranch (π / 2)).2.1) :=
    Bridge.abφθSpec_of_fivePhaseSpec hS
  have hc : GerverFormula.tupleSpec GerverFormula.constants :=
    Classical.epsilon_spec AngledSofa.gerverParameters.exists
  have hconst := AngledSofa.gerverParameters.unique hab hc
  rw [RightAngle.gerverFormula_constants_eq] at hconst
  refine ⟨e, hS, hsofa, hGF, RightAngle.gerverFormula_sofa_eq, hconst, ?_, ?_⟩
  · rw [hGF]; exact RightAngle.isMovingSofa_gerverFormula_sofa
  · rw [hGF]; exact RightAngle.sofaConstant_pi_div_two_eq_volume_gerverFormula_sofa

/-! ## (c): the switch -/

/-- **Theorem 13.6.3(c)**: `ψ - θ/2` is negative on `[π/2, θ₁)` (Gerver type), zero at `θ₁`,
positive on `(θ₁, θ₂]` (obtuse type; at `θ₂`, `ψ = θ₂ - t₁ > θ₂/2`); hence `θ₁` is its only zero
on `[π/2, θ₂]`. -/
theorem clause_c :
    π / 2 < θ₁ ∧ θ₁ < θ₂ ∧
    (∀ θ ∈ Ico (π / 2) θ₁, (fiveBranch θ).2.1 - θ / 2 < 0) ∧
    (fiveBranch θ₁).2.1 - θ₁ / 2 = 0 ∧
    (∀ θ ∈ Ioc θ₁ θ₂, 0 < (fiveBranch θ).2.1 - θ / 2) ∧
    (∀ θ ∈ Icc (π / 2) θ₂, (fiveBranch θ).2.1 - θ / 2 = 0 ↔ θ = θ₁) ∧
    (∀ θ ∈ Ico (π / 2) θ₁, GerverTypeRoot θ (fiveBranch θ).1 (fiveBranch θ).2.1
      (fiveBranch θ).2.2) ∧
    (∀ θ ∈ Ioo θ₁ θ₂, ObtuseTypeRoot θ (fiveBranch θ).1 (fiveBranch θ).2.1
      (fiveBranch θ).2.2) := by
  have hneg : ∀ θ ∈ Ico (π / 2) θ₁, (fiveBranch θ).2.1 - θ / 2 < 0 := fun θ hθ => by
    rw [fiveBranch_of_lt (hθ.2.trans θ₁_lt_θ₂)]
    linarith [Obtuse.Ch21.po.before θ hθ]
  have hzero : (fiveBranch θ₁).2.1 - θ₁ / 2 = 0 := by
    rw [fiveBranch_of_lt θ₁_lt_θ₂, ψ_θ₁]; ring
  have hpos : ∀ θ ∈ Ioc θ₁ θ₂, 0 < (fiveBranch θ).2.1 - θ / 2 := fun θ hθ => by
    rcases eq_or_lt_of_le hθ.2 with e | e
    · subst e
      rw [fiveBranch_θ₂]
      simp only [ObtuseMono.endX]
      linarith [t₂_lt_half]
    · rw [fiveBranch_of_lt e]
      linarith [Obtuse.Ch21.po.after θ ⟨hθ.1, e⟩]
  refine ⟨pi_div_two_lt_θ₁, θ₁_lt_θ₂, hneg, hzero, hpos, fun θ hθ => ⟨fun h => ?_, ?_⟩,
    fun θ hθ => ?_, fun θ hθ => ?_⟩
  · rcases lt_trichotomy θ θ₁ with h1 | h1 | h1
    · exact absurd h (hneg θ ⟨hθ.1, h1⟩).ne
    · exact h1
    · exact absurd h (hpos θ ⟨h1, hθ.2⟩).ne'
  · rintro rfl; exact hzero
  · rw [fiveBranch_of_lt (hθ.2.trans θ₁_lt_θ₂)]; exact gerverRoot_of hθ
  · rw [fiveBranch_of_lt hθ.2]; exact obtuseRoot_of ⟨hθ.1.le, hθ.2.le⟩ hθ.2

/-! ## (e): validity, the moving sofa and the area -/

/-- **Theorem 13.6.3(e)**: for every `θ ∈ (π/2, θ₂)` the conditions (P0)–(P4) of
Theorem 13.5.4 hold at the datum (`FiveSofa.FiveConditions`, with also `u < 1/6`); the five-phase
set `G_θ` is a moving sofa (it is the sofa `obtuseFivePhaseSofa` of the datum, a pattern-I sofa);
and `|G_θ| = ∫_0^θ ρ_β (1 + cos t) dt` (`ObtuseMono.obtuseFiveArea`, with the density table
(13.3) `ObtuseMono.rhoB`). -/
theorem clause_e {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    FiveConditions θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2 ∧
    Gobtuse θ = obtuseFivePhaseSofa θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2 ∧
    (∃ m, IsMovingSofa θ (Gobtuse θ) m) ∧
    (volume (Gobtuse θ)).toReal = ∫ t in (0 : ℝ)..θ,
      ObtuseMono.rhoB θ (fiveBranch θ).1 (fiveBranch θ).2.1
        (obtuseFivePhaseArm θ (fiveBranch θ).1 (fiveBranch θ).2.1 (fiveBranch θ).2.2) t *
        (1 + cos t) := by
  have hI : θ ∈ Ico (π / 2) θ₂ := ⟨hθ.1.le, hθ.2⟩
  have hG : Gobtuse θ = obtuseFivePhaseSofa θ (fiveBranch θ).1 (fiveBranch θ).2.1
      (fiveBranch θ).2.2 := by
    rw [fiveBranch_of_lt hθ.2, Gobtuse, if_pos hθ.2]
  refine ⟨?_, hG, ?_, ?_⟩
  · rw [fiveBranch_of_lt hθ.2]
    exact Obtuse.Ch21.valid θ hθ _ (root_of hI)
  · rw [hG, fiveBranch_of_lt hθ.2]
    exact fiveMoves_of_sigma Obtuse.Ch21.sigma θ hθ.1 hθ.2
  · have := ObtuseMono.obtuseFiveAreaFormula Obtuse.Ch21.po Obtuse.Ch21.valid Obtuse.Ch21.sigma θ hθ
    rw [ObtuseMono.volG] at this
    rw [this, ObtuseMono.obtuseFiveArea, fiveBranch_of_lt hθ.2]
    rfl

end AngledSofa.Paper.T1363
