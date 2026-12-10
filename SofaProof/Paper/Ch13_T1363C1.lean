import SofaProof.Paper.Ch13_T1363Gen
import SofaProof.Paper.Ch21Lem2111
import SofaProof.ObtuseFive.RegEnd5
import SofaProof.ObtuseFive.PivotIface5
import SofaProof.ObtuseFive.GSimpleFinal
import SofaProof.ObtuseFive.PivotCrossing

/-!
# Theorem 13.6.3: the five-phase family is a `C¹` map on `[π/2, θ₂]`

Theorem 13.6.3 opens with "There is a `C¹` map `θ ↦ (λ, φ, ψ)(θ)` on `[π/2, θ₂]`". The map is
`fiveBranch` (in the order `(φ, ψ, λ)` of the specification's `obtuseFivePhaseConstants`): the
unique five-phase root on `[π/2, θ₂)` and, at `θ₂`, the end point `endX = (t₁, θ₂ - t₁, λ₃)` of
part (d) (the three-phase sofa `G_{θ₂}`, with `L = 0`).

The proof follows Section 16.4.3.
* Off the switch `θ₁`, the root is a zero of the Gerver system `PhiG` (for `θ < θ₁`) or of the
  obtuse system `PhiO` (for `θ > θ₁`), and its Jacobian is invertible (Lemma 16.4.2,
  `ObtuseFive.gerverSimple`; Section 16.4.1, `ObtuseFive.obtuseSimple`). The branch coincides
  with the implicit function of the applicable system (`local_gerver`, `local_obtuse`).
  These local statements are proved for any smoothness class `n` of the system, so that the
  same argument gives real analyticity (`Ch13_T1363Ana.lean`).
* At the switch both systems vanish and both Jacobians are invertible, and their first
  variations are related by an invertible triangular map ("Regularity at the switch",
  `ObtuseFive.fderiv_PhiG_apply`). Hence the two implicit functions have the same derivative
  ("the implicit solutions have the same tangent"), and the glued branch is `C¹` ("Recovery of
  λ, φ, ψ now gives C¹ gluing").
* At `θ₂` the branch is the implicit function of the regularized system `(J_O, R, I/L²)`
  ("The implicit function theorem gives ... one-sided extensions at the endpoints"): first the
  two regularized moments give `(φ, λ)` as a function `ObtuseFive.ψ` of `(θ, L)` (`RegEnd4`),
  then the junction along it has `L`-derivative `dJ < 0` (`ObtuseFive.dJ_neg`) and gives `L` as a
  function of `θ`.
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Real Set Filter Topology AngledSofa.ObtuseFive

local notation "E3" => ℝ × ℝ × ℝ
local notation "Q" => (ℝ × ℝ) × (ℝ × ℝ)

/-! ## The map -/

/-- **The five-phase family of Theorem 13.6.3**, as `(φ, ψ, λ)`: the five-phase root for
`θ < θ₂` and the end point `(t₁, θ₂ - t₁, λ₃)` of part (d) for `θ ≥ θ₂`. -/
def fiveBranch (θ : ℝ) : E3 := if θ < θ₂ then obtuseFivePhaseConstants θ else ObtuseMono.endX

theorem fiveBranch_of_lt {θ : ℝ} (h : θ < θ₂) : fiveBranch θ = obtuseFivePhaseConstants θ := by
  simp [fiveBranch, h]

theorem fiveBranch_θ₂ : fiveBranch θ₂ = ObtuseMono.endX := by simp [fiveBranch]

/-! ## Facts about the angles and the roots -/

theorem pi_div_two_lt_θ₁ : π / 2 < θ₁ := Obtuse.Ch21.po.order.1

theorem θ₁_lt_θ₂ : θ₁ < θ₂ := Obtuse.Ch21.po.order.2.1

theorem root_of {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    obtuseTriple θ (obtuseFivePhaseConstants θ) :=
  (Obtuse.Ch21.po.branch.2.2 θ hθ).root

theorem gerverRoot_of {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₁) :
    GerverTypeRoot θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
      (obtuseFivePhaseConstants θ).2.2 := by
  have hψ := Obtuse.Ch21.po.before θ hθ
  rcases root_of ⟨hθ.1, hθ.2.trans θ₁_lt_θ₂⟩ with h | h
  · exact h
  · exact absurd h.2.1 (not_le.mpr hψ)

theorem obtuseRoot_of {θ : ℝ} (hθ : θ ∈ Icc θ₁ θ₂) (h2 : θ < θ₂) :
    ObtuseTypeRoot θ (obtuseFivePhaseConstants θ).1 (obtuseFivePhaseConstants θ).2.1
      (obtuseFivePhaseConstants θ).2.2 := by
  have hI : θ ∈ Ico (π / 2) θ₂ := ⟨pi_div_two_lt_θ₁.le.trans hθ.1, h2⟩
  have hψ : θ / 2 ≤ (obtuseFivePhaseConstants θ).2.1 := by
    rcases eq_or_lt_of_le hθ.1 with e | e
    · subst e; exact (theta1Spec_θ₁ Obtuse.Ch21.po).2.2.ge
    · exact (Obtuse.Ch21.po.after θ ⟨e, h2⟩).le
  rcases root_of hI with h | h
  · exact absurd h.2.2.1 (not_lt.mpr hψ)
  · exact h

theorem continuousWithinAt_consts {θ : ℝ} (hθ : θ ∈ Ico (π / 2) θ₂) :
    ContinuousWithinAt obtuseFivePhaseConstants (Ico (π / 2) θ₂) θ :=
  Obtuse.Ch21.po.branch.1 θ hθ

theorem continuousAt_consts {θ : ℝ} (hθ : θ ∈ Ioo (π / 2) θ₂) :
    ContinuousAt obtuseFivePhaseConstants θ :=
  Obtuse.Ch21.po.branch.1.continuousAt (Ico_mem_nhds hθ.1 hθ.2)

/-- Eventual statements within `[π/2, θ₂)` hold within `[π/2, θ₂]` at a point below `θ₂`. -/
theorem eventually_Icc_of_Ico {x : ℝ} (hx : x < θ₂) {P : ℝ → Prop}
    (h : ∀ᶠ y in 𝓝[Ico (π / 2) θ₂] x, P y) : ∀ᶠ y in 𝓝[Icc (π / 2) θ₂] x, P y := by
  rw [eventually_nhdsWithin_iff] at h ⊢
  filter_upwards [h, Iio_mem_nhds hx] with y h1 h2 h3
  exact h1 ⟨h3.1, h2⟩

theorem isInvertible_of_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →L[ℝ] V) (h : Function.Injective T) : T.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (T : V →ₗ[ℝ] V) h).toContinuousLinearEquiv, by ext; rfl⟩

/-! ## The implicit branches off the switch -/

section Local

variable {n : WithTop ℕ∞} (hn : n ≠ 0)

include hn in
/-- **The Gerver piece** (`π/2 ≤ θ < θ₁`): near each such angle, within `[π/2, θ₂)`, the
branch is the implicit function of the Gerver system, which is `C^n` if the system is. -/
theorem local_gerver (hG : ∀ p ∈ SP, ContDiffAt ℝ n PhiG p) {x : ℝ} (hx : x ∈ Ico (π / 2) θ₁) :
    ∃ g : ℝ → E3, ContDiffAt ℝ n g x ∧
      ∀ᶠ y in 𝓝[Ico (π / 2) θ₂] x, obtuseFivePhaseConstants y = g y := by
  have hxI : x ∈ Ico (π / 2) θ₂ := ⟨hx.1, hx.2.trans θ₁_lt_θ₂⟩
  have hroot := gerverRoot_of hx
  have hdet := gerverSimple x hxI (obtuseFivePhaseConstants x) hroot
  have hinv := isInvertible_of_det_ne hdet
  have hC := hG (x, obtuseFivePhaseConstants x) (Ico_sub_W hxI)
  have hzero : ∀ y ∈ Ico (π / 2) θ₁, PhiG (y, obtuseFivePhaseConstants y) = 0 := by
    intro y hy
    have hyI : y ∈ Ico (π / 2) θ₂ := ⟨hy.1, hy.2.trans θ₁_lt_θ₂⟩
    have hr := gerverRoot_of hy
    exact (obtuseTriple_iff_G hyI ⟨hr.1, hr.2.1, hr.2.2.1⟩).mp (root_of hyI)
  have h0 : ∀ᶠ y in 𝓝[Ico (π / 2) θ₂] x, PhiG (y, obtuseFivePhaseConstants y) = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hx.2] with y hy hyI
    exact hzero y ⟨hyI.1, hy⟩
  exact ⟨_, hC.contDiffAt_implicitFunction hn hinv,
    implicit_eventuallyEq hC hn hinv (continuousWithinAt_consts hxI) h0 (hzero x hx)⟩

include hn in
/-- **The obtuse piece** (`θ₁ < θ < θ₂`). -/
theorem local_obtuse (hO : ∀ p ∈ SP, ContDiffAt ℝ n PhiO p) {x : ℝ} (hx : x ∈ Ioo θ₁ θ₂) :
    ∃ g : ℝ → E3, ContDiffAt ℝ n g x ∧
      ∀ᶠ y in 𝓝[Ico (π / 2) θ₂] x, obtuseFivePhaseConstants y = g y := by
  have hxI : x ∈ Ico (π / 2) θ₂ := ⟨(pi_div_two_lt_θ₁.trans hx.1).le, hx.2⟩
  have hroot := obtuseRoot_of ⟨hx.1.le, hx.2.le⟩ hx.2
  have hψ := Obtuse.Ch21.po.after x hx
  have hdet := obtuseSimple x hxI (obtuseFivePhaseConstants x) hroot hψ
  have hinv := isInvertible_of_det_ne hdet
  have hC := hO (x, obtuseFivePhaseConstants x) (Ico_sub_W hxI)
  have hzero : ∀ y ∈ Icc θ₁ θ₂, y < θ₂ → PhiO (y, obtuseFivePhaseConstants y) = 0 := by
    intro y hy hy2
    exact phiO_of_root ⟨pi_div_two_lt_θ₁.le.trans hy.1, hy2⟩ (obtuseRoot_of hy hy2)
  have h0 : ∀ᶠ y in 𝓝[Ico (π / 2) θ₂] x, PhiO (y, obtuseFivePhaseConstants y) = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds hx.1] with y hy hyI
    exact hzero y ⟨hy.le, hyI.2.le⟩ hyI.2
  exact ⟨_, hC.contDiffAt_implicitFunction hn hinv,
    implicit_eventuallyEq hC hn hinv (continuousWithinAt_consts hxI) h0
      (hzero x ⟨hx.1.le, hx.2.le⟩ hx.2)⟩

/-! ## The switch `θ₁` -/

/-- The interface root `p₁ = (θ₁, c(θ₁))`. -/
def p₁ : ℝ × E3 := (θ₁, obtuseFivePhaseConstants θ₁)

theorem θ₁_mem : θ₁ ∈ Ico (π / 2) θ₂ := ⟨pi_div_two_lt_θ₁.le, θ₁_lt_θ₂⟩

theorem root_θ₁ : ObtuseTypeRoot θ₁ (obtuseFivePhaseConstants θ₁).1
    (obtuseFivePhaseConstants θ₁).2.1 (obtuseFivePhaseConstants θ₁).2.2 :=
  obtuseRoot_of ⟨le_rfl, θ₁_lt_θ₂.le⟩ θ₁_lt_θ₂

theorem ψ_θ₁ : (obtuseFivePhaseConstants θ₁).2.1 = θ₁ / 2 := (theta1Spec_θ₁ Obtuse.Ch21.po).2.2

theorem interface_dets :
    LinearMap.det (partialC PhiG p₁ : E3 →ₗ[ℝ] E3) ≠ 0 ∧
      LinearMap.det (partialC PhiO p₁ : E3 →ₗ[ℝ] E3) ≠ 0 :=
  let h := interface_regular θ₁_mem root_θ₁ ψ_θ₁
  ⟨h.1, h.2.1⟩

theorem phiG_p₁ : PhiG p₁ = 0 := phiG_of_interface θ₁_mem root_θ₁ ψ_θ₁

theorem phiO_p₁ : PhiO p₁ = 0 := phiO_of_root θ₁_mem root_θ₁

/-- The derivative of the implicit function of a system at `p₁`. -/
def implDeriv (Φ : ℝ × E3 → E3) : ℝ →L[ℝ] E3 :=
  -(partialC Φ p₁).inverse ∘L (fderiv ℝ Φ p₁ ∘L ContinuousLinearMap.inl ℝ ℝ E3)

/-- **The two implicit curves have the same tangent at the switch** ("Regularity at the switch",
Section 16.4.3). -/
theorem implDeriv_eq : implDeriv PhiG = implDeriv PhiO := by
  have hW := Ico_sub_W θ₁_mem
  have h0 := deltaI_of_interface θ₁_mem root_θ₁ ψ_θ₁
  have key : ∀ v : ℝ × E3, fderiv ℝ PhiG p₁ v = Bif p₁ (fderiv ℝ PhiO p₁ v) :=
    fderiv_PhiG_apply (p0 := p₁) hW ψ_θ₁ h0
  have hGi := isInvertible_of_det_ne interface_dets.1
  have hOi := isInvertible_of_det_ne interface_dets.2
  refine ContinuousLinearMap.ext fun t => ?_
  set w := (fderiv ℝ PhiO p₁ ∘L ContinuousLinearMap.inl ℝ ℝ E3) t
  set y := (partialC PhiO p₁).inverse w
  have hy : partialC PhiG p₁ y = (fderiv ℝ PhiG p₁ ∘L ContinuousLinearMap.inl ℝ ℝ E3) t := by
    have e1 : partialC PhiG p₁ y = Bif p₁ (partialC PhiO p₁ y) := key _
    rw [e1, hOi.self_apply_inverse]
    exact (key _).symm
  show -((partialC PhiG p₁).inverse ((fderiv ℝ PhiG p₁ ∘L ContinuousLinearMap.inl ℝ ℝ E3) t)) =
    -((partialC PhiO p₁).inverse ((fderiv ℝ PhiO p₁ ∘L ContinuousLinearMap.inl ℝ ℝ E3) t))
  rw [← hy, hGi.inverse_apply_self]

include hn in
/-- **The Gerver side of the switch**: on `(θ₁ - ε, θ₁]` the branch is the implicit function of
the Gerver system. -/
theorem interface_left (hG : ∀ p ∈ SP, ContDiffAt ℝ n PhiG p) :
    ∃ g : ℝ → E3, ContDiffAt ℝ n g θ₁ ∧ HasFDerivAt g (implDeriv PhiG) θ₁ ∧
      ∀ᶠ y in 𝓝[≤] θ₁, obtuseFivePhaseConstants y = g y := by
  have hC := hG p₁ (Ico_sub_W θ₁_mem)
  have hinv := isInvertible_of_det_ne interface_dets.1
  have hzero : ∀ y ∈ Ioc (π / 2) θ₁, PhiG (y, obtuseFivePhaseConstants y) = 0 := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with e | e
    · subst e; exact phiG_p₁
    · have hyI : y ∈ Ico (π / 2) θ₂ := ⟨hy.1.le, e.trans θ₁_lt_θ₂⟩
      have hr := gerverRoot_of ⟨hy.1.le, e⟩
      exact (obtuseTriple_iff_G hyI ⟨hr.1, hr.2.1, hr.2.2.1⟩).mp (root_of hyI)
  have h0 : ∀ᶠ y in 𝓝[≤] θ₁, PhiG (y, obtuseFivePhaseConstants y) = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds pi_div_two_lt_θ₁] with y hy hy'
    exact hzero y ⟨hy, hy'⟩
  refine ⟨_, hC.contDiffAt_implicitFunction hn hinv,
    (hC.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt,
    implicit_eventuallyEq hC hn hinv
      (continuousAt_consts ⟨pi_div_two_lt_θ₁, θ₁_lt_θ₂⟩).continuousWithinAt h0 phiG_p₁⟩

include hn in
/-- **The obtuse side of the switch**: on `[θ₁, θ₁ + ε)` the branch is the implicit function of
the obtuse system. -/
theorem interface_right (hO : ∀ p ∈ SP, ContDiffAt ℝ n PhiO p) :
    ∃ g : ℝ → E3, ContDiffAt ℝ n g θ₁ ∧ HasFDerivAt g (implDeriv PhiO) θ₁ ∧
      ∀ᶠ y in 𝓝[≥] θ₁, obtuseFivePhaseConstants y = g y := by
  have hC := hO p₁ (Ico_sub_W θ₁_mem)
  have hinv := isInvertible_of_det_ne interface_dets.2
  have h0 : ∀ᶠ y in 𝓝[≥] θ₁, PhiO (y, obtuseFivePhaseConstants y) = 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds θ₁_lt_θ₂] with y hy hy'
    exact phiO_of_root ⟨pi_div_two_lt_θ₁.le.trans hy', hy⟩ (obtuseRoot_of ⟨hy', hy.le⟩ hy)
  refine ⟨_, hC.contDiffAt_implicitFunction hn hinv,
    (hC.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt,
    implicit_eventuallyEq hC hn hinv
      (continuousAt_consts ⟨pi_div_two_lt_θ₁, θ₁_lt_θ₂⟩).continuousWithinAt h0 phiO_p₁⟩

end Local

/-! ## The end point `θ₂` -/

section End

theorem GJ_base : GJ ((θ₂, 0) : ℝ × ℝ) = 0 := by
  show jq (((θ₂, 0) : ℝ × ℝ), ObtuseFive.ψ (θ₂, 0)) = 0
  rw [ψ_self]; exact jq_base

/-- The `L`-derivative of the junction along the regularized moments is `dJ`. -/
theorem fderiv_GJ_L (hd : DifferentiableAt ℝ GJ ((θ₂, 0) : ℝ × ℝ)) :
    fderiv ℝ GJ ((θ₂, 0) : ℝ × ℝ) (0, 1) = dJ := by
  have h1 : HasDerivAt (fun L : ℝ => ((θ₂, L) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  exact h2.unique hasDerivAt_Jline

theorem GJ_Linv (hd : DifferentiableAt ℝ GJ ((θ₂, 0) : ℝ × ℝ)) :
    (fderiv ℝ GJ ((θ₂, 0) : ℝ × ℝ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  refine isInvertible_of_injective _ fun a b h => ?_
  have e : ∀ x : ℝ, (fderiv ℝ GJ ((θ₂, 0) : ℝ × ℝ) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) x = x * dJ := by
    intro x
    have : ((0 : ℝ), x) = x • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, this, map_smul,
      fderiv_GJ_L hd, smul_eq_mul]
  rw [e, e] at h
  exact mul_right_cancel₀ dJ_neg.ne h

/-- The branch constants near `θ₂` from the left are zeros of the regularized system. -/
theorem consts_near_θ₂ :
    ∀ᶠ θ in 𝓝[<] θ₂, θ₁ < θ ∧ θ ∈ Ioo (π / 2) θ₂ ∧
      Mreg (((θ, θ - (obtuseFivePhaseConstants θ).2.1 - (obtuseFivePhaseConstants θ).1)),
        ((obtuseFivePhaseConstants θ).1, (obtuseFivePhaseConstants θ).2.2)) = 0 ∧
      jq (((θ, θ - (obtuseFivePhaseConstants θ).2.1 - (obtuseFivePhaseConstants θ).1)),
        ((obtuseFivePhaseConstants θ).1, (obtuseFivePhaseConstants θ).2.2)) = 0 := by
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds θ₁_lt_θ₂), eventually_Ioo,
    self_mem_nhdsWithin] with θ h1 hθ hθ2
  refine ⟨h1, hθ, ?_⟩
  set c := obtuseFivePhaseConstants θ
  have hr := obtuseRoot_of ⟨h1.le, hθ2.le⟩ hθ2
  have hO := phiO_of_root ⟨hθ.1.le, hθ.2⟩ hr
  rw [phiO_eq_zero_iff] at hO
  obtain ⟨hJ, hI, hR⟩ := hO
  have hL : 0 < θ - c.2.1 - c.1 := by linarith [hr.2.2.1]
  have eP : Pq ((θ, θ - c.2.1 - c.1), (c.1, c.2.2)) = (θ, c) := by
    simp only [Pq]
    ext <;> simp
  refine ⟨Prod.ext ?_ ?_, ?_⟩
  · show MIreg ((θ, θ - c.2.1 - c.1), (c.1, c.2.2)) = 0
    have e := momentIO_eq θ c.1 (θ - c.2.1 - c.1) c.2.2
    rw [show θ - c.1 - (θ - c.2.1 - c.1) = c.2.1 by ring] at e
    have hI' : momentIO θ c.1 c.2.1 c.2.2 = 0 := hI
    rw [hI'] at e
    rcases mul_eq_zero.mp e.symm with h | h
    · exact absurd h (pow_pos hL 2).ne'
    · exact h
  · show MRreg ((θ, θ - c.2.1 - c.1), (c.1, c.2.2)) = 0
    unfold MRreg
    rw [show θ - c.1 - (θ - c.2.1 - c.1) = c.2.1 by ring]
    exact hR
  · show JOf (Pq ((θ, θ - c.2.1 - c.1), (c.1, c.2.2))) = 0
    rw [eP]; exact hJ

variable {n : WithTop ℕ∞} (hn : n ≠ 0)

include hn in
/-- **The branch at `θ₂`**: within `[π/2, θ₂]`, near `θ₂`, the branch is `cOf (θ, ℓ θ)`, where
`ℓ` solves the junction along the regularized moments. If the regularized system is `C^n`
there (through `ObtuseFive.ψ` and `jq`), so is this model. -/
theorem local_end (hψ : ContDiffAt ℝ n ObtuseFive.ψ ((θ₂, 0) : ℝ × ℝ))
    (hj : ContDiffAt ℝ n jq bQ) :
    ∃ g : ℝ → E3, ContDiffAt ℝ n g θ₂ ∧ ∀ᶠ y in 𝓝[Icc (π / 2) θ₂] θ₂, fiveBranch y = g y := by
  have hpair : ContDiffAt ℝ n (fun p : ℝ × ℝ => (p, ObtuseFive.ψ p)) ((θ₂, 0) : ℝ × ℝ) :=
    contDiffAt_id.prodMk hψ
  have hj' : ContDiffAt ℝ n jq (((θ₂, 0) : ℝ × ℝ), ObtuseFive.ψ (θ₂, 0)) := by
    rw [ψ_self]; exact hj
  have hGJ : ContDiffAt ℝ n GJ ((θ₂, 0) : ℝ × ℝ) :=
    ContDiffAt.comp (f := fun p : ℝ × ℝ => (p, ObtuseFive.ψ p)) ((θ₂, 0) : ℝ × ℝ) hj' hpair
  have hdiff : DifferentiableAt ℝ GJ ((θ₂, 0) : ℝ × ℝ) := hGJ.differentiableAt hn
  have hinv := GJ_Linv hdiff
  set ℓ := hGJ.implicitFunction hn hinv with hℓ
  have hℓ0 : ℓ θ₂ = 0 := hGJ.implicitFunction_apply_self hn hinv
  have hℓc : ContDiffAt ℝ n ℓ θ₂ := hGJ.contDiffAt_implicitFunction hn hinv
  -- the model `θ ↦ cOf (θ, ℓ θ)`
  have hq : ContDiffAt ℝ n (fun θ => ((θ, ℓ θ) : ℝ × ℝ)) θ₂ := contDiffAt_id.prodMk hℓc
  have hψ' : ContDiffAt ℝ n ObtuseFive.ψ ((θ₂, ℓ θ₂) : ℝ × ℝ) := by rw [hℓ0]; exact hψ
  have hψc : ContDiffAt ℝ n (fun θ => ObtuseFive.ψ (θ, ℓ θ)) θ₂ := hψ'.comp θ₂ hq
  have hmodel : ContDiffAt ℝ n (fun θ => cOf (θ, ℓ θ)) θ₂ := by
    unfold cOf
    exact (contDiffAt_fst.comp θ₂ hψc).prodMk
      (((contDiffAt_id.sub (contDiffAt_fst.comp θ₂ hψc)).sub hℓc).prodMk
        (contDiffAt_snd.comp θ₂ hψc))
  refine ⟨_, hmodel, ?_⟩
  -- identification
  have Hψ := cdAt_Mreg.eventually_apply_eq_iff_implicitFunction one_ne_zero Tb_inv
  have Hℓ := hGJ.eventually_apply_eq_iff_implicitFunction hn hinv
  have hT := obtuseBranchEndθ₂_of_regEnd obtuseFiveInputs.unique regularizedEndθ₂
  rw [ObtuseMono.ObtuseBranchEndθ₂] at hT
  set C := obtuseFivePhaseConstants with hC
  have hTq : Tendsto (fun θ => (((θ, θ - (C θ).2.1 - (C θ).1)), ((C θ).1, (C θ).2.2)) : ℝ → Q)
      (𝓝[<] θ₂) (𝓝 bQ) := by
    have h1 : Tendsto (fun θ : ℝ => θ) (𝓝[<] θ₂) (𝓝 θ₂) := nhdsWithin_le_nhds
    have h2 := (continuous_fst.tendsto _).comp hT
    have h3 := ((continuous_fst.comp continuous_snd).tendsto _).comp hT
    have h4 := ((continuous_snd.comp continuous_snd).tendsto _).comp hT
    have e : bQ = ((θ₂, θ₂ - ObtuseMono.endX.2.1 - ObtuseMono.endX.1),
        (ObtuseMono.endX.1, ObtuseMono.endX.2.2)) := by
      simp only [bQ, ObtuseMono.endX, lam₀]
      congr 2; ring
    rw [e]
    exact (h1.prodMk_nhds ((h1.sub h3).sub h2)).prodMk_nhds (h2.prodMk_nhds h4)
  have hTp : Tendsto (fun θ => ((θ, θ - (C θ).2.1 - (C θ).1) : ℝ × ℝ)) (𝓝[<] θ₂)
      (𝓝 ((θ₂, 0) : ℝ × ℝ)) := by
    have := (continuous_fst.tendsto _).comp hTq
    exact this
  have hleft : ∀ᶠ θ in 𝓝[<] θ₂, fiveBranch θ = cOf (θ, ℓ θ) := by
    filter_upwards [consts_near_θ₂, hTq.eventually Hψ, hTp.eventually Hℓ, self_mem_nhdsWithin]
      with θ hθ hψe hℓe hθ2
    obtain ⟨-, -, hM, hJ⟩ := hθ
    have e1 : ObtuseFive.ψ (θ, θ - (C θ).2.1 - (C θ).1) = ((C θ).1, (C θ).2.2) :=
      hψe.mp (by rw [hM, Mreg_base])
    have e2 : ℓ θ = θ - (C θ).2.1 - (C θ).1 := by
      refine hℓe.mp ?_
      show jq (((θ, θ - (C θ).2.1 - (C θ).1) : ℝ × ℝ),
        ObtuseFive.ψ (θ, θ - (C θ).2.1 - (C θ).1)) = GJ ((θ₂, 0) : ℝ × ℝ)
      rw [e1, hJ, GJ_base]
    rw [fiveBranch_of_lt hθ2, e2]
    unfold cOf
    rw [e1]
    ext <;> simp [hC]
  rw [eventually_nhdsWithin_iff]
  have hleft' := eventually_nhdsWithin_iff.mp hleft
  filter_upwards [hleft'] with y hy hyI
  rcases eq_or_lt_of_le hyI.2 with e | e
  · subst e
    rw [fiveBranch_θ₂, hℓ0, cOf_base]
  · exact hy e

end End

/-! ## The `C¹` statement -/

theorem local_model_one :
    ∀ x ∈ Icc (π / 2) θ₂, ∃ g : ℝ → E3, ContDiffAt ℝ 1 g x ∧
      ∀ᶠ y in 𝓝[Icc (π / 2) θ₂] x, fiveBranch y = g y := by
  have hG : ∀ p ∈ SP, ContDiffAt ℝ 1 PhiG p := fun p hp =>
    contDiffOn_PhiG.contDiffAt (isOpen_SP.mem_nhds hp)
  have hO : ∀ p ∈ SP, ContDiffAt ℝ 1 PhiO p := fun p hp =>
    contDiffOn_PhiO.contDiffAt (isOpen_SP.mem_nhds hp)
  have hb : ∀ x, x < θ₂ → ∀ g : ℝ → E3,
      (∀ᶠ y in 𝓝[Ico (π / 2) θ₂] x, obtuseFivePhaseConstants y = g y) →
      ∀ᶠ y in 𝓝[Icc (π / 2) θ₂] x, fiveBranch y = g y := by
    intro x hx g h
    refine eventually_Icc_of_Ico hx ?_
    filter_upwards [h, self_mem_nhdsWithin] with y h1 h2
    rw [fiveBranch_of_lt h2.2, h1]
  intro x hx
  rcases lt_trichotomy x θ₁ with h | rfl | h
  · obtain ⟨g, hg, he⟩ := local_gerver one_ne_zero hG ⟨hx.1, h⟩
    exact ⟨g, hg, hb x (h.trans θ₁_lt_θ₂) g he⟩
  · -- the switch: glue the two implicit functions
    obtain ⟨g₁, hg₁, hd₁, he₁⟩ := interface_left one_ne_zero hG
    obtain ⟨g₂, hg₂, hd₂, he₂⟩ := interface_right one_ne_zero hO
    have hd : fderiv ℝ g₁ θ₁ = fderiv ℝ g₂ θ₁ := by rw [hd₁.fderiv, hd₂.fderiv, implDeriv_eq]
    have hnear : ∀ᶠ y in 𝓝 θ₁, fiveBranch y = obtuseFivePhaseConstants y := by
      filter_upwards [Iio_mem_nhds θ₁_lt_θ₂] with y hy
      exact fiveBranch_of_lt hy
    have hl : ∀ᶠ y in 𝓝[≤] θ₁, fiveBranch y = g₁ y := by
      filter_upwards [nhdsWithin_le_nhds hnear, he₁] with y h1 h2
      rw [h1, h2]
    have hr : ∀ᶠ y in 𝓝[≥] θ₁, fiveBranch y = g₂ y := by
      filter_upwards [nhdsWithin_le_nhds hnear, he₂] with y h1 h2
      rw [h1, h2]
    exact ⟨fiveBranch, contDiffAt_one_glue hg₁ hg₂ hd hl hr,
      Eventually.of_forall fun _ => rfl⟩
  · rcases eq_or_lt_of_le hx.2 with e | e
    · subst e
      exact local_end one_ne_zero (ψ_cd.self_of_nhds) (cd_jq.contDiffAt (isOpen_UQ.mem_nhds bQ_mem))
    · obtain ⟨g, hg, he⟩ := local_obtuse one_ne_zero hO ⟨h, e⟩
      exact ⟨g, hg, hb x e g he⟩

/-- **Theorem 13.6.3, the opening sentence**: the five-phase family `θ ↦ (φ, ψ, λ)(θ)` is a `C¹`
map on `[π/2, θ₂]`. -/
theorem fiveBranch_contDiffOn : ContDiffOn ℝ 1 fiveBranch (Icc (π / 2) θ₂) :=
  contDiffOn_of_local (by decide) local_model_one

end AngledSofa.Paper.T1363
