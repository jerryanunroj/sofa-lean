import SofaProof.ObtuseFive.RootSmooth
import SofaProof.ObtuseFive.FiveUniqueRed

/-!
# `LocalBranch` from the simplicity of the roots (Section 16.4.3)

Section 16.4.3, "Counting the solutions": "the implicit function theorem continues each member
uniquely". Away from the interface `ψ = θ / 2`, the roots near a root `c₀` at `θ₀` are the zeros
of one of the two systems `PhiG`, `PhiO`, which are `C¹` (`RootSmooth.lean`). We apply the
implicit function theorem (`local_branch_of_strict`). The only inputs left open are
* `GerverSimple`: the partial Jacobian of `PhiG` in `(φ, ψ, λ)` has nonzero determinant at every
  Gerver root (Lemma 16.4.2, "Every Gerver match with `0 < φ < ψ ≤ H_*` is simple");
* `ObtuseSimple`: the same for `PhiO` at every obtuse-type root with `ψ > θ / 2`
  (Section 16.4.1: the excess `S` has `S_L > 0` by Lemma 16.4.1, and the moment matrix is
  invertible);
* `InterfaceBranch`: the conclusion of `LocalBranch` at the roots on the interface
  `ψ = θ / 2` ("Regularity at the switch", Section 16.4.3).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-- The partial derivative of a map of `(θ, c)` in `c`. -/
def partialC (Φ : ℝ × E3 → E3) (p : ℝ × E3) : E3 →L[ℝ] E3 :=
  fderiv ℝ Φ p ∘L ContinuousLinearMap.inr ℝ ℝ E3

/-- **Lemma 16.4.2 (simplicity on the full Gerver triangle)**: at every Gerver root over
`[π/2, θ₂)` the partial Jacobian of the Gerver system in `(φ, ψ, λ)` has nonzero determinant. -/
def GerverSimple : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c : E3, GerverTypeRoot θ c.1 c.2.1 c.2.2 →
    LinearMap.det (partialC PhiG (θ, c) : E3 →ₗ[ℝ] E3) ≠ 0

/-- **Section 16.4.1 (the pivots of the obtuse system, Lemma 16.4.1)**: at every obtuse-type
root over `[π/2, θ₂)` with `ψ > θ / 2` the partial Jacobian of the obtuse system in
`(φ, ψ, λ)` has nonzero determinant. -/
def ObtuseSimple : Prop :=
  ∀ θ ∈ Ico (π / 2) θ₂, ∀ c : E3, ObtuseTypeRoot θ c.1 c.2.1 c.2.2 → θ / 2 < c.2.1 →
    LinearMap.det (partialC PhiO (θ, c) : E3 →ₗ[ℝ] E3) ≠ 0

/-- The conclusion of `LocalBranch` at one root. -/
def BranchAt (θ₀ : ℝ) (c₀ : E3) : Prop :=
  ∃ r > 0,
    (∀ θ ∈ Ico (π / 2) θ₂, |θ - θ₀| < r → ∀ c c', obtuseTriple θ c → obtuseTriple θ c' →
      dist c c₀ < r → dist c' c₀ < r → c = c') ∧
    ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, θ ∈ Ico (π / 2) θ₂ → ∃ c, obtuseTriple θ c ∧ dist c c₀ < ε

/-- **"Regularity at the switch"** (Section 16.4.3): the roots near a root on the interface
`ψ = θ / 2` form a single branch. -/
def InterfaceBranch : Prop :=
  ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀, obtuseTriple θ₀ c₀ → c₀.2.1 = θ₀ / 2 → BranchAt θ₀ c₀

theorem localBranch_of_branchAt (h : ∀ θ₀ ∈ Ico (π / 2) θ₂, ∀ c₀, obtuseTriple θ₀ c₀ →
    BranchAt θ₀ c₀) : LocalBranch := h

theorem isInvertible_of_det_ne {L : E3 →L[ℝ] E3} (h : LinearMap.det (L : E3 →ₗ[ℝ] E3) ≠ 0) :
    L.IsInvertible := by
  have hu : IsUnit (L : E3 →ₗ[ℝ] E3) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  have hb : Function.Bijective (L : E3 →ₗ[ℝ] E3) := (Module.End.isUnit_iff _).mp hu
  exact ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

theorem Ico_sub_W {θ : ℝ} (h : θ ∈ Ico (π / 2) θ₂) : θ ∈ AngW :=
  ⟨by linarith [pi_pos, h.1], h.2.trans θ₂_lt_two_pi_div_three⟩

/-- **The branch from the implicit function theorem**, on an open set `Ω` where the roots are
exactly the zeros of a `C¹` system `Φ`. -/
theorem branchAt_of_system {Φ : ℝ × E3 → E3} {θ₀ : ℝ} {c₀ : E3} (hθ₀ : θ₀ ∈ Ico (π / 2) θ₂)
    (hC : ContDiffOn ℝ 1 Φ SP) (hdet : LinearMap.det (partialC Φ (θ₀, c₀) : E3 →ₗ[ℝ] E3) ≠ 0)
    (h0 : Φ (θ₀, c₀) = 0) {Ω : Set (ℝ × E3)} (hΩ : IsOpen Ω) (hmem : (θ₀, c₀) ∈ Ω)
    (hiff : ∀ θ ∈ Ico (π / 2) θ₂, ∀ c, (θ, c) ∈ Ω → (obtuseTriple θ c ↔ Φ (θ, c) = 0)) :
    BranchAt θ₀ c₀ := by
  have hSP : (θ₀, c₀) ∈ SP := Ico_sub_W hθ₀
  have hd : HasStrictFDerivAt Φ (fderiv ℝ Φ (θ₀, c₀)) (θ₀, c₀) :=
    (hC.contDiffAt (isOpen_SP.mem_nhds hSP)).hasStrictFDerivAt (by norm_num)
  obtain ⟨r, hr, huniq, hex⟩ := local_branch_of_strict hd (isInvertible_of_det_ne hdet) h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ _ hmem
  have hin : ∀ θ c, |θ - θ₀| < δ → dist c c₀ < δ → (θ, c) ∈ Ω := fun θ c h1 h2 =>
    hball (by rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]; exact max_lt h1 h2)
  refine ⟨min r δ, lt_min hr hδ, fun θ hθ hθd c c' hc hc' hd1 hd2 => ?_, fun ε hε => ?_⟩
  · have m1 := lt_of_lt_of_le hθd (min_le_right _ _)
    have e1 := (hiff θ hθ c (hin θ c m1 (lt_of_lt_of_le hd1 (min_le_right _ _)))).mp hc
    have e2 := (hiff θ hθ c' (hin θ c' m1 (lt_of_lt_of_le hd2 (min_le_right _ _)))).mp hc'
    exact huniq θ c c' (lt_of_lt_of_le hθd (min_le_left _ _))
      (lt_of_lt_of_le hd1 (min_le_left _ _)) (lt_of_lt_of_le hd2 (min_le_left _ _)) e1 e2
  · have hnear : ∀ᶠ θ in 𝓝 θ₀, |θ - θ₀| < δ := by
      filter_upwards [Metric.ball_mem_nhds θ₀ hδ] with θ hθ
      rwa [Metric.mem_ball, Real.dist_eq] at hθ
    filter_upwards [hex (min ε δ) (lt_min hε hδ), hnear] with θ ⟨c, hc0, hcd⟩ hθd hθ
    refine ⟨c, (hiff θ hθ c (hin θ c hθd (lt_of_lt_of_le hcd (min_le_right _ _)))).mpr hc0,
      lt_of_lt_of_le hcd (min_le_left _ _)⟩

/-! ## The roots as zeros of the two systems -/

theorem phiG_eq_zero_iff {p : ℝ × E3} : PhiG p = 0 ↔ JG p = 0 ∧ MIG p = 0 ∧ MRG p = 0 := by
  simp only [PhiG, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

theorem phiO_eq_zero_iff {p : ℝ × E3} :
    PhiO p = 0 ↔ JOf p = 0 ∧ momentIO p.1 p.2.1 p.2.2.1 p.2.2.2 = 0 ∧
      momentRO p.1 p.2.1 p.2.2.1 p.2.2.2 = 0 := by
  simp only [PhiO, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]

/-- The open Gerver region `0 < φ < ψ < θ / 2`. -/
def ΩG : Set (ℝ × E3) := {p | 0 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.1 / 2}

/-- The open obtuse region `0 < φ`, `θ / 2 < ψ < θ - φ`. -/
def ΩO : Set (ℝ × E3) := {p | 0 < p.2.1 ∧ p.1 / 2 < p.2.2.1 ∧ p.2.2.1 < p.1 - p.2.1}

theorem isOpen_ΩG : IsOpen ΩG := by
  unfold ΩG
  exact (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_snd.fst continuous_snd.snd.fst).inter
      (isOpen_lt continuous_snd.snd.fst (continuous_fst.div_const 2)))

theorem isOpen_ΩO : IsOpen ΩO := by
  unfold ΩO
  exact (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt (continuous_fst.div_const 2) continuous_snd.snd.fst).inter
      (isOpen_lt continuous_snd.snd.fst (continuous_fst.sub continuous_snd.fst)))

theorem obtuseTriple_iff_G {θ : ℝ} {c : E3} (hθ : θ ∈ Ico (π / 2) θ₂) (hc : (θ, c) ∈ ΩG) :
    obtuseTriple θ c ↔ PhiG (θ, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hφψ, hψ⟩ := hc
  simp only at hφ hφψ hψ
  have hπ : θ < π := hθ.2.trans θ₂_lt_pi'
  have hθ0 : 0 < θ := by linarith [pi_pos, hθ.1]
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ0 hπ).ne'
  rw [phiG_eq_zero_iff]
  constructor
  · rintro (⟨-, -, -, hJ, hM⟩ | ⟨-, h1, -⟩)
    · have hm := (matching_iff hs (by linarith)
        (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mp hM
      obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
      exact ⟨sub_eq_zero.mpr hJ, e1 ▸ hm.1, e2 ▸ hm.2⟩
    · exact absurd h1 (not_le.mpr hψ)
  · rintro ⟨hJ0, hI, hR⟩
    have hJ : fIV θ φ ψ lam (θ - φ) = gI θ lam φ := sub_eq_zero.mp hJ0
    obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
    refine Or.inl ⟨hφ, hφψ, hψ, hJ, (matching_iff hs (by linarith)
      (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mpr ⟨e1 ▸ hI, e2 ▸ hR⟩⟩

theorem obtuseTriple_iff_O {θ : ℝ} {c : E3} (hθ : θ ∈ Ico (π / 2) θ₂) (hc : (θ, c) ∈ ΩO) :
    obtuseTriple θ c ↔ PhiO (θ, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hψ1, hψ2⟩ := hc
  simp only at hφ hψ1 hψ2
  have hπ : θ < π := hθ.2.trans θ₂_lt_pi'
  have key := obtuseTypeMatch_iff (φ := φ) (ψ := ψ) (lam := lam) hθ.1 hπ hφ.le (by linarith)
    hψ1.le (by linarith)
  rw [phiO_eq_zero_iff]
  constructor
  · rintro (⟨-, -, h1, -⟩ | ⟨-, -, -, hM⟩)
    · exact absurd h1 (not_lt.mpr hψ1.le)
    · obtain ⟨hJ, hI, hR⟩ := key.mp hM
      exact ⟨junctionO_iff_JOf.mp hJ, hI, hR⟩
  · rintro ⟨hJ, hI, hR⟩
    exact Or.inr ⟨hφ, hψ1.le, hψ2, key.mpr ⟨junctionO_iff_JOf.mpr hJ, hI, hR⟩⟩

/-! ## Assembly -/

/-- **`LocalBranch`** (Section 16.4.3, "Counting the solutions"), from the simplicity of the
roots off the interface and the regularity at the switch. -/
theorem localBranch_of (hG : GerverSimple) (hO : ObtuseSimple) (hI : InterfaceBranch) :
    LocalBranch := by
  refine localBranch_of_branchAt fun θ₀ hθ₀ c₀ hc₀ => ?_
  obtain ⟨φ, ψ, lam⟩ := c₀
  rcases lt_trichotomy ψ (θ₀ / 2) with h | h | h
  · have hroot : GerverTypeRoot θ₀ φ ψ lam := by
      rcases hc₀ with hc | hc
      · exact hc
      · exact absurd hc.2.1 (not_le.mpr h)
    have hmem : (θ₀, (φ, ψ, lam)) ∈ ΩG := ⟨hroot.1, hroot.2.1, hroot.2.2.1⟩
    exact branchAt_of_system hθ₀ contDiffOn_PhiG (hG θ₀ hθ₀ _ hroot)
      ((obtuseTriple_iff_G hθ₀ hmem).mp hc₀) isOpen_ΩG hmem
      fun θ hθ c hc => obtuseTriple_iff_G hθ hc
  · exact hI θ₀ hθ₀ _ hc₀ h
  · have hroot : ObtuseTypeRoot θ₀ φ ψ lam := by
      rcases hc₀ with hc | hc
      · exact absurd hc.2.2.1 (not_lt.mpr h.le)
      · exact hc
    have hmem : (θ₀, (φ, ψ, lam)) ∈ ΩO := ⟨hroot.1, h, hroot.2.2.1⟩
    exact branchAt_of_system hθ₀ contDiffOn_PhiO (hO θ₀ hθ₀ _ hroot h)
      ((obtuseTriple_iff_O hθ₀ hmem).mp hc₀) isOpen_ΩO hmem
      fun θ hθ c hc => obtuseTriple_iff_O hθ hc

end AngledSofa.ObtuseFive
