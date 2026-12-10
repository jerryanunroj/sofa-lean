import SofaProof.ObtuseMono.ClusterTheta2
import SofaProof.ObtuseFive.InterfaceRed2

/-!
# The exclusions at `θ₂` from the regularized endpoint (Sections 16.4.1 and 16.4.3)

Section 16.4.3 ends the proof of Theorem 13.6.3(a)–(d) with "At `θ₂` only the regularized zero
remains. The implicit function theorem gives real analyticity on each open branch and one-sided
extensions at the endpoints". The regularized zero is the zero-length solution of
Section 16.4.1 ("The regularized endpoint"): the system `(J_O, R, I / L²)` has a nondegenerate
zero at `L = 0`, `θ = θ₂` ("This is the remaining pivot of the regularized system"). It is the
point `endX = (t₂, θ₂ - t₂, lam3 θ₂ t₂)` of the three-phase sofa `G_{θ₂}`.

We state the part of this that concerns the roots to the left of `θ₂` as `RegularizedEndθ₂`:
for `θ < θ₂` close to `θ₂` there are five-phase roots arbitrarily close to `endX`. Together with
the uniqueness of the root below `θ₂` (`FiveUnique`, Theorem 13.6.3(b)) we prove:

* `lateObtuse_of_regEnd`: the obtuse order near `θ₂` (`LateObtuse`), without
  `GerverNoneAtθ₂`;
* `obtuseBranchEndθ₂_of_regEnd`: the end point of the branch (`ObtuseMono.ObtuseBranchEndθ₂`,
  Theorem 13.6.3(a),(d));
* with the simplicity of the matches at `θ₂` itself, the two exclusions at `θ₂`:
  `obtuseNoneAtθ₂Strict_of` (`ObtuseMono.ObtuseNoneAtθ₂Strict`) and `gerverNoneAtθ₂Strict_of`
  (`GerverNoneAtθ₂Strict`).

The argument for the exclusions is the one of "Counting the solutions" in Section 16.4.3: a
simple match at `θ₂` continues to the left by the implicit function theorem
(`implicit_curve_θ₂`). Its continuation is a root, and the roots near `endX` are roots as well.
Uniqueness below `θ₂` then forces the match to be `endX`. That is impossible, since every match
has positive length `L = θ - ψ - φ` and `endX` has `L = 0` (`false_of_left_roots`). On the interface
`ψ = θ₂ / 2` the Gerver continuation enters the Gerver region to the left, because its `ψ`-slope
exceeds the slope `1/2` of the interface ("Regularity at the switch", Section 16.4.3).

Conversely, `RegularizedEndθ₂` follows from `ObtuseBranchEndθ₂` (`regEnd_of_branchEnd`). So,
given `FiveUnique`, it is exactly the end point statement of Theorem 13.6.3(d).

## Why the order `ψ > θ/2` on `(θ₁, θ₂)` is not used

`ObtuseParameters.after` (the obtuse order on `(θ₁, θ₂)`) is derived in `Assembly.lean` from
`LateObtuse`, and `LateObtuse` is derived from `GerverNoneAtθ₂Strict`
(`ObtuseFiveInputs.late`). So a proof of `GerverNoneAtθ₂Strict` from `ObtuseParameters` would be
circular. The proofs below use only `FiveUnique`, which the assembly obtains without the
exclusions at `θ₂` (`ObtuseFiveInputs.unique`).
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real Set Filter Topology AngledSofa.FivePhase

local notation "E3" => ℝ × ℝ × ℝ

/-! ## The named inputs at `θ₂` -/

/-- **The regularized endpoint** (Section 16.4.1, "The regularized endpoint", with the implicit
function theorem of Section 16.4.3: "At `θ₂` only the regularized zero remains ... one-sided
extensions at the endpoints"; Theorem 13.6.3(d)). For `θ < θ₂` close to `θ₂` there are
five-phase roots arbitrarily close to the zero-length point `endX`. -/
def RegularizedEndθ₂ : Prop :=
  ∀ ε > 0, ∀ᶠ θ in 𝓝[<] θ₂, ∃ c : E3, obtuseTriple θ c ∧ dist c ObtuseMono.endX < ε

/-- **Lemma 16.4.2 at `θ = θ₂`** (simplicity on the full Gerver triangle; the paper works on
`[π/2, θ₂]`, while `GerverSimple` covers `[π/2, θ₂)`): the Gerver system has an invertible
partial Jacobian at every Gerver root at `θ₂`. -/
def GerverSimpleθ₂ : Prop :=
  ∀ c : E3, GerverTypeRoot θ₂ c.1 c.2.1 c.2.2 →
    LinearMap.det (partialC PhiG (θ₂, c) : E3 →ₗ[ℝ] E3) ≠ 0

/-- **The pivots of the obtuse system at `θ = θ₂`** (Section 16.4.1 and Lemma 16.4.1; the proved
`ObtuseSimple` covers `[π/2, θ₂)`): the obtuse system has an invertible partial Jacobian at
every obtuse root at `θ₂` with `ψ > θ₂ / 2`. -/
def ObtuseSimpleθ₂ : Prop :=
  ∀ c : E3, ObtuseTypeRoot θ₂ c.1 c.2.1 c.2.2 → θ₂ / 2 < c.2.1 →
    LinearMap.det (partialC PhiO (θ₂, c) : E3 →ₗ[ℝ] E3) ≠ 0

/-- **"Regularity at the switch" at `θ = θ₂`** (Section 16.4.3): the statement of
`InterfaceTransversal'` at the endpoint `θ₂`. -/
def InterfaceTransversalθ₂ : Prop :=
  ∀ c₀ : E3, ObtuseTypeRoot θ₂ c₀.1 c₀.2.1 c₀.2.2 → c₀.2.1 = θ₂ / 2 →
    LinearMap.det (partialC PhiG (θ₂, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    LinearMap.det (partialC PhiO (θ₂, c₀) : E3 →ₗ[ℝ] E3) ≠ 0 ∧
    psiSlope PhiG (θ₂, c₀) = psiSlope PhiO (θ₂, c₀) ∧ 1 / 2 < psiSlope PhiO (θ₂, c₀)

/-! ## Facts about `θ₂` and `endX` -/

theorem θ₂_mem_W : θ₂ ∈ AngW :=
  ⟨by linarith [pi_pos, pi_div_two_lt_θ₂'], θ₂_lt_two_pi_div_three⟩

theorem endX_sum : ObtuseMono.endX.1 + ObtuseMono.endX.2.1 = θ₂ := by
  show ObtuseMono.t₂ + (θ₂ - ObtuseMono.t₂) = θ₂
  ring

theorem t₂_lt_half : ObtuseMono.t₂ < θ₂ / 2 := by
  rw [ObtuseMono.t₂_eq_tTwo]
  exact ThreePhaseMatch.tTwo_lt_half pi_div_two_lt_θ₂' θ₂_lt_pi'

theorem eventually_Ioo : ∀ᶠ θ in 𝓝[<] θ₂, θ ∈ Ioo (π / 2) θ₂ := by
  have h1 : ∀ᶠ θ in 𝓝[<] θ₂, π / 2 < θ := nhdsWithin_le_nhds (lt_mem_nhds pi_div_two_lt_θ₂')
  filter_upwards [h1, self_mem_nhdsWithin] with θ h1 h2
  exact ⟨h1, h2⟩

theorem dist_snd_fst_le (c c' : E3) : |c.2.1 - c'.2.1| ≤ dist c c' := by
  rw [← Real.dist_eq, Prod.dist_eq, Prod.dist_eq]
  exact (le_max_left _ _).trans (le_max_right _ _)

/-! ## The regularized endpoint gives the end of the branch -/

/-- **The branch ends at `endX`** (Theorem 13.6.3(a),(d)), from the regularized endpoint and the
uniqueness of the root. -/
theorem obtuseBranchEndθ₂_of_regEnd (hU : FiveUnique) (hR : RegularizedEndθ₂) :
    ObtuseMono.ObtuseBranchEndθ₂ := by
  rw [ObtuseMono.ObtuseBranchEndθ₂, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR ε hε, eventually_Ioo] with θ hc hθ
  obtain ⟨c, hc, hd⟩ := hc
  rwa [← eq_constants hU (Ioo_subset_Ico_self hθ) hc]

/-- The converse: given `FiveUnique`, `RegularizedEndθ₂` is the end point statement. -/
theorem regEnd_of_branchEnd (hU : FiveUnique) (h : ObtuseMono.ObtuseBranchEndθ₂) :
    RegularizedEndθ₂ := by
  intro ε hε
  have h1 : ∀ᶠ θ in 𝓝[<] θ₂, dist (obtuseFivePhaseConstants θ) ObtuseMono.endX < ε :=
    h (Metric.ball_mem_nhds _ hε)
  filter_upwards [h1, eventually_Ioo] with θ h1 hθ
  exact ⟨_, root_constants hU (Ioo_subset_Ico_self hθ), h1⟩

/-- **The obtuse order near `θ₂`** (`LateObtuse`), from the regularized endpoint and the
uniqueness of the root: the roots near `endX` have `ψ` near `θ₂ - t₂ > θ₂ / 2`. -/
theorem lateObtuse_of_regEnd (hU : FiveUnique) (hR : RegularizedEndθ₂) : LateObtuse := by
  set m := θ₂ / 2 - ObtuseMono.t₂ with hm_def
  have hm : 0 < m := by have := t₂_lt_half; linarith
  have h1 : ∀ᶠ θ in 𝓝[<] θ₂, θ₂ - m < θ :=
    nhdsWithin_le_nhds (lt_mem_nhds (by linarith))
  obtain ⟨θ, ⟨c, hc, hd⟩, hθm, hθ⟩ := ((hR _ (half_pos hm)).and (h1.and eventually_Ioo)).exists
  refine ⟨θ, hθ, fun c' hc' => ?_⟩
  have e : c' = c := (hU θ (Ioo_subset_Ico_self hθ)).unique hc' hc
  subst e
  have h2 := (dist_snd_fst_le c' ObtuseMono.endX).trans_lt hd
  have h3 : ObtuseMono.endX.2.1 = θ₂ - ObtuseMono.t₂ := rfl
  rw [h3, abs_lt] at h2
  linarith [hθ.2]

/-! ## Left continuation at `θ₂` -/

/-- A match at `θ₂` with positive length that is a limit of roots from the left contradicts
the regularized endpoint and the uniqueness of the root. -/
theorem false_of_left_roots (hU : FiveUnique) (hR : RegularizedEndθ₂) {c₀ : E3}
    (hsum : c₀.1 + c₀.2.1 < θ₂)
    (hleft : ∀ ε > 0, ∀ᶠ θ in 𝓝[<] θ₂, ∃ c, obtuseTriple θ c ∧ dist c c₀ < ε) : False := by
  have hne : c₀ ≠ ObtuseMono.endX := by
    intro h
    rw [h, endX_sum] at hsum
    exact lt_irrefl _ hsum
  have hρ : 0 < dist c₀ ObtuseMono.endX := dist_pos.mpr hne
  obtain ⟨θ, ⟨c, hc, hd⟩, ⟨c', hc', hd'⟩, hθ⟩ :=
    ((hleft _ (half_pos hρ)).and ((hR _ (half_pos hρ)).and eventually_Ioo)).exists
  have e : c = c' := (hU θ (Ioo_subset_Ico_self hθ)).unique hc hc'
  subst e
  have := dist_triangle c₀ c ObtuseMono.endX
  rw [dist_comm] at hd
  linarith

/-- **The implicit curve at `θ₂`** of a `C¹` system with invertible partial Jacobian at a zero
(the statement of `implicit_curve` at the endpoint). -/
theorem implicit_curve_θ₂ {Φ : ℝ × E3 → E3} {c₀ : E3} (hC : ContDiffOn ℝ 1 Φ SP)
    (hdet : LinearMap.det (partialC Φ (θ₂, c₀) : E3 →ₗ[ℝ] E3) ≠ 0) (h0 : Φ (θ₂, c₀) = 0) :
    ∃ cf : ℝ → E3, cf θ₂ = c₀ ∧
      HasDerivAt (fun θ => (cf θ).2.1 - θ / 2) (psiSlope Φ (θ₂, c₀) - 1 / 2) θ₂ ∧
      Tendsto cf (𝓝 θ₂) (𝓝 c₀) ∧ ∀ᶠ θ in 𝓝 θ₂, Φ (θ, cf θ) = 0 := by
  have hSP : (θ₂, c₀) ∈ SP := θ₂_mem_W
  have hd : HasStrictFDerivAt Φ (fderiv ℝ Φ (θ₂, c₀)) (θ₂, c₀) :=
    (hC.contDiffAt (isOpen_SP.mem_nhds hSP)).hasStrictFDerivAt (by norm_num)
  have hinv := isInvertible_of_det_ne hdet
  have H := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  have hF := hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have hT := hd.tendsto_implicitFunctionOfProdDomain hinv
  set cf := hd.implicitFunctionOfProdDomain hinv
  have e0 : cf θ₂ = c₀ := H.self_of_nhds.mp rfl
  refine ⟨cf, e0, ?_, hT, ?_⟩
  · have h2 := (hF.hasFDerivAt.snd.fst).hasDerivAt
    have h3 := h2.sub ((hasDerivAt_id θ₂).div_const 2)
    exact h3
  · have hp : Tendsto (fun θ => (θ, cf θ)) (𝓝 θ₂) (𝓝 (θ₂, c₀)) := tendsto_id.prodMk_nhds hT
    filter_upwards [hp.eventually H] with θ hθ
    have h1 := hθ.mpr rfl
    rwa [h0] at h1

theorem left_roots_of_curve {cf : ℝ → E3} {c₀ : E3} (hT : Tendsto cf (𝓝 θ₂) (𝓝 c₀))
    (hroot : ∀ᶠ θ in 𝓝[<] θ₂, obtuseTriple θ (cf θ)) :
    ∀ ε > 0, ∀ᶠ θ in 𝓝[<] θ₂, ∃ c, obtuseTriple θ c ∧ dist c c₀ < ε := by
  intro ε hε
  have h1 : ∀ᶠ θ in 𝓝 θ₂, dist (cf θ) c₀ < ε := hT (Metric.ball_mem_nhds c₀ hε)
  filter_upwards [hroot, nhdsWithin_le_nhds h1] with θ h1 h2
  exact ⟨cf θ, h1, h2⟩

theorem eventually_mem_of_curve {cf : ℝ → E3} {c₀ : E3} (hT : Tendsto cf (𝓝 θ₂) (𝓝 c₀))
    {Ω : Set (ℝ × E3)} (hΩ : IsOpen Ω) (hm : (θ₂, c₀) ∈ Ω) :
    ∀ᶠ θ in 𝓝 θ₂, (θ, cf θ) ∈ Ω :=
  (tendsto_id.prodMk_nhds hT) (hΩ.mem_nhds hm)

/-! ## The matches at `θ₂` are zeros of the systems -/

theorem phiG_zero_θ₂ {c : E3} (h : GerverTypeRoot θ₂ c.1 c.2.1 c.2.2) : PhiG (θ₂, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hφψ, hψ, hJ, hM⟩ := h
  simp only at hφ hφψ hψ
  have hθ := pi_div_two_lt_θ₂'
  have hs : sin θ₂ ≠ 0 := (sin_pos_W θ₂_mem_W).ne'
  rw [phiG_eq_zero_iff]
  have hm := (matching_iff hs (by linarith)
    (continuous_fivePhaseArm hφψ.le (by linarith) hJ)).mp hM
  obtain ⟨e1, e2⟩ := moments_eq_split hφ.le hφψ.le hψ.le hJ
  exact ⟨sub_eq_zero.mpr hJ, e1 ▸ hm.1, e2 ▸ hm.2⟩

theorem phiO_zero_θ₂ {c : E3} (h : ObtuseTypeRoot θ₂ c.1 c.2.1 c.2.2) : PhiO (θ₂, c) = 0 := by
  obtain ⟨φ, ψ, lam⟩ := c
  obtain ⟨hφ, hψ1, hψ2, hM⟩ := h
  simp only at hφ hψ1 hψ2
  obtain ⟨hJ, hI, hR⟩ := (obtuseTypeMatch_iff (φ := φ) (ψ := ψ) (lam := lam)
    pi_div_two_lt_θ₂'.le θ₂_lt_pi' hφ.le (by linarith) hψ1 (by linarith)).mp hM
  exact phiO_eq_zero_iff.mpr ⟨junctionO_iff_JOf.mp hJ, hI, hR⟩

/-- An interface root at `θ₂` is a zero of the Gerver system (the statement of
`phiG_of_interface` at the endpoint). -/
theorem phiG_interface_θ₂ {c : E3} (h : ObtuseTypeRoot θ₂ c.1 c.2.1 c.2.2)
    (he : c.2.1 = θ₂ / 2) : PhiG (θ₂, c) = 0 := by
  have hO := phiO_zero_θ₂ h
  obtain ⟨φ, ψ, lam⟩ := c
  simp only at he
  subst he
  obtain ⟨hJ, hI, hR⟩ := phiO_eq_zero_iff.mp hO
  have e : θ₂ - θ₂ / 2 = θ₂ / 2 := by ring
  have hs : sin θ₂ ≠ 0 := (sin_pos_W θ₂_mem_W).ne'
  simp only [JOf, sub_self, C₀_zero, S₁_zero, mul_one, zero_mul, add_zero, e] at hJ
  have hmid : fMid θ₂ φ lam (θ₂ / 2) = gII θ₂ φ lam (θ₂ / 2) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hJ).resolve_right hs)
  have hfun := fIV_refl_eq_gII hmid
  refine phiG_eq_zero_iff.mpr ⟨?_, ?_, ?_⟩
  · simp only [JG]
    rw [hfun, gII_self, sub_self]
  · simp only [momentIO, e] at hI
    simp only [MIG, yIV, hfun, e, intervalIntegral.integral_same, add_zero]
    exact hI
  · simp only [momentRO, e] at hR
    simp only [MRG, yIV, hfun, e, intervalIntegral.integral_same, add_zero]
    exact hR

/-! ## The two exclusions -/

/-- **No obtuse-type root at `θ₂` past the interface** (Section 16.4.3: "At `θ₂` only the
regularized zero remains"), from the regularized endpoint, the uniqueness of the root below
`θ₂`, and the pivots of the obtuse system at `θ₂`. -/
theorem obtuseNoneAtθ₂Strict_of (hU : FiveUnique) (hR : RegularizedEndθ₂)
    (hO : ObtuseSimpleθ₂) : ObtuseMono.ObtuseNoneAtθ₂Strict := by
  intro φ ψ lam hψ hroot
  have hroot' : ObtuseTypeRoot θ₂ (φ, ψ, lam).1 (φ, ψ, lam).2.1 (φ, ψ, lam).2.2 := hroot
  obtain ⟨cf, -, -, hT, hz⟩ :=
    implicit_curve_θ₂ contDiffOn_PhiO (hO _ hroot' hψ) (phiO_zero_θ₂ hroot')
  have hm : ((θ₂, (φ, ψ, lam)) : ℝ × E3) ∈ ΩO := ⟨hroot.1, hψ, hroot.2.2.1⟩
  have hΩ := eventually_mem_of_curve hT isOpen_ΩO hm
  refine false_of_left_roots hU hR (c₀ := (φ, ψ, lam))
    (by simp only; linarith [hroot.2.2.1]) (left_roots_of_curve hT ?_)
  filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hΩ, eventually_Ioo] with θ h1 h2 h3
  exact (obtuseTriple_iff_O (Ioo_subset_Ico_self h3) h2).mpr h1

/-- **No Gerver match at `θ₂` with `0 < φ < ψ ≤ θ₂ / 2`** (Section 16.4.3: "Compactness now
excludes Gerver solutions immediately to the right, hence all the way to `θ₂`"; "At `θ₂` only
the regularized zero remains"), from the regularized endpoint, the uniqueness of the root below
`θ₂`, Lemma 16.4.2 at `θ₂`, and the regularity at the switch at `θ₂`. -/
theorem gerverNoneAtθ₂Strict_of (hU : FiveUnique) (hR : RegularizedEndθ₂)
    (hG : GerverSimpleθ₂) (hI : InterfaceTransversalθ₂) : GerverNoneAtθ₂Strict := by
  intro φ ψ lam hφ hφψ hψ hM
  have hsum : (φ, ψ, lam).1 + (φ, ψ, lam).2.1 < θ₂ := by simp only; linarith
  rcases hψ.lt_or_eq with hlt | heq
  · -- the strict Gerver order: continue the Gerver system to the left
    have hroot : GerverTypeRoot θ₂ (φ, ψ, lam).1 (φ, ψ, lam).2.1 (φ, ψ, lam).2.2 :=
      ⟨hφ, hφψ, hlt, hM⟩
    obtain ⟨cf, -, -, hT, hz⟩ :=
      implicit_curve_θ₂ contDiffOn_PhiG (hG _ hroot) (phiG_zero_θ₂ hroot)
    have hm : ((θ₂, (φ, ψ, lam)) : ℝ × E3) ∈ ΩG := ⟨hφ, hφψ, hlt⟩
    have hΩ := eventually_mem_of_curve hT isOpen_ΩG hm
    refine false_of_left_roots hU hR hsum (left_roots_of_curve hT ?_)
    filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hΩ, eventually_Ioo] with
      θ h1 h2 h3
    exact (obtuseTriple_iff_G (Ioo_subset_Ico_self h3) h2).mpr h1
  · -- the interface `ψ = θ₂ / 2`: the Gerver continuation enters the Gerver region on the left
    subst heq
    have hs : sin θ₂ ≠ 0 := (sin_pos_W θ₂_mem_W).ne'
    have hroot : ObtuseTypeRoot θ₂ (φ, θ₂ / 2, lam).1 (φ, θ₂ / 2, lam).2.1
        (φ, θ₂ / 2, lam).2.2 :=
      ⟨hφ, le_rfl, by simp only; linarith, (gerverTypeMatch_half_iff hs).mp hM⟩
    obtain ⟨hdetG, -, hsl, hsl2⟩ := hI _ hroot rfl
    obtain ⟨cf, e0, hD, hT, hz⟩ :=
      implicit_curve_θ₂ contDiffOn_PhiG hdetG (phiG_interface_θ₂ hroot rfl)
    have hd : 0 < psiSlope PhiG (θ₂, (φ, θ₂ / 2, lam)) - 1 / 2 := by rw [hsl]; linarith
    have hg0 : (cf θ₂).2.1 - θ₂ / 2 = 0 := by rw [e0]; simp only; ring
    have hsign := sign_near hd hD hg0
    let Ω₁ : Set (ℝ × E3) := {p | 0 < p.2.1 ∧ p.2.1 < p.2.2.1}
    have hΩ₁ : IsOpen Ω₁ := (isOpen_lt continuous_const continuous_snd.fst).inter
      (isOpen_lt continuous_snd.fst continuous_snd.snd.fst)
    have hm : ((θ₂, (φ, θ₂ / 2, lam)) : ℝ × E3) ∈ Ω₁ := ⟨hφ, hφψ⟩
    have hΩ := eventually_mem_of_curve hT hΩ₁ hm
    refine false_of_left_roots hU hR hsum (left_roots_of_curve hT ?_)
    filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hΩ, nhdsWithin_le_nhds hsign,
      eventually_Ioo] with θ h1 h2 h3 h4
    have hneg := h3.1 h4.2
    have hG' : ((θ, cf θ) : ℝ × E3) ∈ ΩG := ⟨h2.1, h2.2, by simp only at hneg ⊢; linarith⟩
    exact (obtuseTriple_iff_G (Ioo_subset_Ico_self h4) hG').mpr h1

end AngledSofa.ObtuseFive
