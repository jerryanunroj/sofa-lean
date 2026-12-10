import SofaProof.Paper.Ch10_T1064Cap
import SofaProof.Acute.FiveContactBalance
import SofaProof.Acute.FiveInjCond

/-!
# Definition 10.2.1 is not vacuous: the five-phase cap at the solution

For five-phase data solving the matching equation (`FiveSofa.RA.Setup θ φ ψ λ`: `0 < θ ≤ π/2`,
`0 < φ < ψ < θ/2`, the junction and `q(φ) = E_B(θ − ψ)`), the spec-frame cap
`K = Acute.fiveCap θ φ ψ λ` satisfies the cap-level Definition 10.2.1 (`Paper.IsFivePhaseCap`,
`Ch10_D1021Cap.lean`), including the piecewise-`C¹` clause (`C¹` off the phase boundaries
`{φ, ψ, θ − ψ, θ − φ}`):

* contacts: `c_α^K = (Ca1, Ca2)`, `c_β^K = (Cb1, Cb2)` on `[0, θ]` (`d1021_contactA`,
  `d1021_contactB`; at the endpoints via the one-sided limits of `v⁺_K`, Theorem 2.1.3 of
  sofa-formal, `d1021_vtxM_of_left`, `d1021_vtxP_of_right`);
* arms: `f = fivePhaseArm θ φ ψ λ`, `g = f(θ − ·)` on `[0, θ]` (`d1021_armF`, `d1021_armG`);
* densities: `σ_K((α(u), α(x)]) = ∫_u^x ρ_α` with `ρ_α = rhoA` (`arcFn_al_sub`), which is the
  table on each open phase (`d1021_densA`, `d1021_densB`).

Main statements: `isFivePhaseCap_fiveCap`, and `exists_fivePhaseCap_matching` (for `φ* < θ ≤ π/2`
the cap at `fivePhaseConstants θ` is a five-phase cap solving (10.3)), so the hypotheses of
`theorem1064_cap` and `prop1052_cap_matching` are satisfiable. The cap has `y(0) = (τ, 1)`, the
paper's normalization `y(0) = (0, 1)` translated by `(τ, 0)` (the translated cap is not
separately shown to be five-phase here).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology FivePhase FiveSofa
open scoped RealInnerProductSpace

/-- A left limit of `v⁺_K` along a translated parameter is `v⁻_K`. -/
theorem d1021_vtxM_of_left {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (c : ℝ) {a b : ℝ}
    (hab : a < b) {P : ℝ → ℝ²} (hP : Continuous P) (h : ∀ t ∈ Ioo a b, vtxP K (t + c) = P t) :
    vtxM K (b + c) = P b := by
  have h1 : Tendsto (fun t => t + c) (𝓝[<] b) (𝓝[<] (b + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const c).tendsto b).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simp only [mem_Iio] at ht ⊢; linarith)
  have h2 := (tendsto_vtxP_left hK hne (b + c)).comp h1
  have h3 : Tendsto P (𝓝[<] b) (𝓝 (P b)) := (hP.tendsto b).mono_left nhdsWithin_le_nhds
  have h4 : (vtxP K ∘ fun t => t + c) =ᶠ[𝓝[<] b] P := by
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact h t ht
  exact tendsto_nhds_unique (h2.congr' h4) h3

/-- A right limit of `v⁺_K` along a translated parameter is `v⁺_K`. -/
theorem d1021_vtxP_of_right {K : Set ℝ²} (hK : IsCompact K) (hne : K.Nonempty) (c : ℝ) {a b : ℝ}
    (hab : a < b) {P : ℝ → ℝ²} (hP : Continuous P) (h : ∀ t ∈ Ioo a b, vtxP K (t + c) = P t) :
    vtxP K (a + c) = P a := by
  have h1 : Tendsto (fun t => t + c) (𝓝[>] a) (𝓝[>] (a + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const c).tendsto a).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simp only [mem_Ioi] at ht ⊢; linarith)
  have h2 := (tendsto_vtxP_right hK hne (a + c)).comp h1
  have h3 : Tendsto P (𝓝[>] a) (𝓝 (P a)) := (hP.tendsto a).mono_left nhdsWithin_le_nhds
  have h4 : (vtxP K ∘ fun t => t + c) =ᶠ[𝓝[>] a] P := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact h t ht
  exact tendsto_nhds_unique (h2.congr' h4) h3

/-- A scalar function with a derivative continuous on an open set is `C¹` there. -/
theorem d1021_contDiffOn_one {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ U, HasDerivAt f (f' t) t) (hc : ContinuousOn f' U) : ContDiffOn ℝ 1 f U := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hc.congr fun t ht => (hd t ht).deriv

theorem d1021_contDiffOn_pt {U : Set ℝ} {a b : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hb : ContDiffOn ℝ 1 b U) : ContDiffOn ℝ 1 (fun t => FiveSofa.pt (a t) (b t)) U := by
  have e : (fun t => FiveSofa.pt (a t) (b t)) =
      fun t => a t • FiveSofa.pt 1 0 + b t • FiveSofa.pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp
  rw [e]
  exact (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)

section D1021Ex

variable {θ φ ψ lam : ℝ} (S : RA.Setup θ φ ψ lam)
include S

local notation "𝔣" => fivePhaseArm θ φ ψ lam

local notation "𝒦" => Acute.fiveCap θ φ ψ lam

set_option linter.unusedSectionVars false

theorem d1021_rhoA_continuousAt {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    ContinuousAt (rhoA θ φ ψ lam) t := by
  simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or] at ht
  obtain ⟨h1, h2, h3⟩ := ht
  have hG := continuous_Ga (θ := θ) S.continuous_arm
  rcases lt_or_gt_of_ne h1 with a | a
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds a] with s hs
    rw [rhoA, if_pos (le_of_lt hs)]
  rcases lt_or_gt_of_ne h2 with b | b
  · refine hG.continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds a b] with s hs
    rw [S.rhoA_of_mid hs.1 hs.2.le]
  rcases lt_or_gt_of_ne h3 with c | c
  · refine ((by fun_prop : Continuous fun s => (1 + Ga θ 𝔣 s) / 2)).continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds b c] with s hs
    rw [S.rhoA_of_IV hs.1 hs.2.le]
  · refine (continuousAt_const (y := (1 / 2 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds c] with s hs
    rw [S.rhoA_of_V hs]

theorem d1021_isOpen_V : IsOpen (breaks θ φ ψ)ᶜ :=
  (((Set.finite_singleton _).insert _).insert _ : (breaks θ φ ψ).Finite).isClosed.isOpen_compl

theorem d1021_rhoA_continuousOn : ContinuousOn (rhoA θ φ ψ lam) (breaks θ φ ψ)ᶜ :=
  fun _ ht => ((d1021_rhoA_continuousAt S) ht).continuousWithinAt

theorem d1021_Ca1_C1 : ContDiffOn ℝ 1 (Ca1 θ 𝔣) (breaks θ φ ψ)ᶜ :=
  d1021_contDiffOn_one (d1021_isOpen_V S) (fun _ ht => S.hasDerivAt_Ca1 ht)
    (((d1021_rhoA_continuousOn S).mul (by fun_prop : Continuous fun t => cos (θ - t)).continuousOn).neg)

theorem d1021_Ca2_C1 : ContDiffOn ℝ 1 (Ca2 θ 𝔣) (breaks θ φ ψ)ᶜ :=
  d1021_contDiffOn_one (d1021_isOpen_V S) (fun _ ht => S.hasDerivAt_Ca2 ht)
    ((d1021_rhoA_continuousOn S).mul (by fun_prop : Continuous fun t => sin (θ - t)).continuousOn)

theorem d1021_contactA {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveContactA θ 𝒦 t = FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
  have hP : Continuous fun t => FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t) := by
    have := continuous_Ca1 (θ := θ) S.hf
    have := continuous_Ca2 (θ := θ) S.hf
    unfold FiveSofa.pt; fun_prop
  unfold fiveContactA
  split_ifs with h
  · exact S.vtxP_al ⟨ht.1, h⟩
  · have hθ : t = θ := le_antisymm ht.2 (not_lt.1 h)
    subst hθ
    have := d1021_vtxM_of_left S.isCompact_fiveCap (S.fiveCap_nonempty) (π / 2 - t) S.h0 hP
      (fun s hs => S.vtxP_al ⟨hs.1.le, hs.2⟩)
    exact this

theorem d1021_contactB {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveContactB θ 𝒦 t = FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
  have hP : Continuous fun t => FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t) := by
    have := continuous_Cb1 (θ := θ) S.hf
    have := continuous_Cb2 (θ := θ) S.hf
    unfold FiveSofa.pt; fun_prop
  unfold fiveContactB
  split_ifs with h
  · rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have := d1021_vtxP_of_right S.isCompact_fiveCap (S.fiveCap_nonempty) (π / 2) S.h0 hP
        (fun s hs => S.vtxP_be ⟨hs.1, hs.2.le⟩)
      simpa using this
    · exact S.vtxP_be ⟨h0, ht.2⟩
  · exact S.vtxM_be ⟨S.h0.trans_le (not_lt.1 h), ht.2⟩

theorem d1021_armF {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveArmF θ 𝒦 t = 𝔣 t := by
  rw [fiveArmF, d1021_contactA S ht, S.outerC_fiveCap ht, inner_eq]
  simp only [PiLp.sub_apply, FiveSofa.pt_zero, FiveSofa.pt_one, Acute.v_al_zero, Acute.v_al_one,
    Ca1, Ca2]
  linear_combination 𝔣 t * sin_sq_add_cos_sq (θ - t)

theorem d1021_armG {t : ℝ} (ht : t ∈ Icc 0 θ) :
    fiveArmG θ 𝒦 t = 𝔣 (θ - t) := by
  rw [fiveArmG, d1021_contactB S ht, S.outerC_fiveCap ht, inner_eq]
  simp only [PiLp.sub_apply, FiveSofa.pt_zero, FiveSofa.pt_one, Acute.v_be_zero, Acute.v_be_one,
    Cb1, Cb2]
  linear_combination 𝔣 (θ - t) * sin_sq_add_cos_sq t

/-- `σ_K` has density `ρ_α` on any open phase `(a, b) ⊆ (0, θ)` on which `ρ_α = r`. -/
theorem d1021_densA {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ θ) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Ioo a b, rhoA θ φ ψ lam t = r t) : PhaseDensity 𝒦 (Acute.al θ) r a b := by
  intro u x hu hux hx
  rw [sigmaK_Ioc S.isCompact_fiveCap S.fiveCap_nonempty,
    S.arcFn_al_sub (ha.trans hu.le) hux (hx.trans_le hb),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hux fun t ht =>
      S.rhoA_nonneg ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hux] at ht
  exact hr t ⟨hu.trans_le ht.1, ht.2.trans_lt hx⟩

/-- `σ_K` has density `ρ_β(t) = ρ_α(θ − t)` on any open phase `(a, b) ⊆ (0, θ)` on which it is `r`. -/
theorem d1021_densB {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ θ) {r : ℝ → ℝ}
    (hr : ∀ t ∈ Ioo a b, rhoA θ φ ψ lam (θ - t) = r t) : PhaseDensity 𝒦 Acute.be r a b := by
  intro u x hu hux hx
  rw [sigmaK_Ioc S.isCompact_fiveCap S.fiveCap_nonempty,
    S.arcFn_be_sub (ha.trans_lt hu) hux (hx.le.trans hb),
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hux fun t ht =>
      S.rhoA_nonneg ⟨by linarith [ht.2, hx, hb], by linarith [ht.1, hu, ha]⟩)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hux] at ht
  exact hr t ⟨hu.trans_le ht.1, ht.2.trans_lt hx⟩

/-- **Definition 10.2.1 is not vacuous**: the spec-frame five-phase cap `fiveCap θ φ ψ λ` at
five-phase data solving the matching equation (`FiveSofa.RA.Setup θ φ ψ λ`, in particular at the
solution of Theorem 10.5.1) is a five-phase cap with parameters `(φ, ψ)`. -/
theorem isFivePhaseCap_fiveCap : IsFivePhaseCap θ φ ψ 𝒦 := by
  have hφ := S.φpos
  have hφψ := S.φψ
  have hψ := S.ψθ
  have h0 := S.h0
  have mem : ∀ {t : ℝ}, 0 ≤ t → t ≤ θ → t ∈ Icc 0 θ := fun a b => ⟨a, b⟩
  have hGt : ∀ {t : ℝ}, t ∈ Icc 0 θ →
      Ga θ 𝔣 t = (fiveArmG θ 𝒦 t - tan (θ / 2)) / sin θ := fun ht => by
    rw [d1021_armG S ht, Ga]
  have hFt : ∀ {t : ℝ}, t ∈ Icc 0 θ →
      Ga θ 𝔣 (θ - t) = (fiveArmF θ 𝒦 t - tan (θ / 2)) / sin θ := fun ht => by
    rw [d1021_armF S ht, Ga, sub_sub_cancel]
  -- the contacts
  have hcA : ContinuousOn (fiveContactA θ 𝒦) (Icc 0 θ) := by
    have := continuous_Ca1 (θ := θ) S.hf
    have := continuous_Ca2 (θ := θ) S.hf
    refine (by unfold FiveSofa.pt; fun_prop :
      Continuous fun t => FiveSofa.pt (Ca1 θ 𝔣 t) (Ca2 θ 𝔣 t)).continuousOn.congr
      fun t ht => d1021_contactA S ht
  have hcB : ContinuousOn (fiveContactB θ 𝒦) (Icc 0 θ) := by
    have := continuous_Cb1 (θ := θ) S.hf
    have := continuous_Cb2 (θ := θ) S.hf
    refine (by unfold FiveSofa.pt; fun_prop :
      Continuous fun t => FiveSofa.pt (Cb1 θ 𝔣 t) (Cb2 θ 𝔣 t)).continuousOn.congr
      fun t ht => d1021_contactB S ht
  -- piecewise `C¹`
  have hZ : (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ).Finite := by
    have hb : (breaks θ φ ψ).Finite := ((Set.finite_singleton _).insert _).insert _
    exact hb.union (hb.image _)
  have hpw : ContDiffOn ℝ 1 (fiveContactA θ 𝒦)
        (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) ∧
      ContDiffOn ℝ 1 (fiveContactB θ 𝒦)
        (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) := by
    have hsub : Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ) ⊆
        (breaks θ φ ψ)ᶜ := fun t ht hb => ht.2 (Or.inl hb)
    have hsub' : MapsTo (fun t => θ - t)
        (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) (breaks θ φ ψ)ᶜ :=
      fun t ht hb => ht.2 (Or.inr ⟨θ - t, hb, sub_sub_cancel θ t⟩)
    have hmem : ∀ {t}, t ∈ Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ) →
        t ∈ Icc 0 θ := fun ht => Ioo_subset_Icc_self ht.1
    have hrefl : ContDiff ℝ 1 fun t : ℝ => θ - t := by fun_prop
    refine ⟨?_, ?_⟩
    · refine (d1021_contDiffOn_pt ((d1021_Ca1_C1 S).mono hsub) ((d1021_Ca2_C1 S).mono hsub)).congr
        fun t ht => d1021_contactA S (hmem ht)
    · have e1 : Cb1 θ 𝔣 = fun u => Mid θ 𝔣 - Ca1 θ 𝔣 (θ - u) := funext (Cb1_eq S.hf)
      have e2 : Cb2 θ 𝔣 = fun u => Ca2 θ 𝔣 (θ - u) := funext (Cb2_eq S.hf)
      have c1 : ContDiffOn ℝ 1 (Cb1 θ 𝔣)
          (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) := by
        rw [e1]
        exact contDiffOn_const.sub ((d1021_Ca1_C1 S).comp hrefl.contDiffOn hsub')
      have c2 : ContDiffOn ℝ 1 (Cb2 θ 𝔣)
          (Ioo 0 θ \ (breaks θ φ ψ ∪ (fun b => θ - b) '' breaks θ φ ψ)) := by
        rw [e2]
        exact (d1021_Ca2_C1 S).comp hrefl.contDiffOn hsub'
      exact (d1021_contDiffOn_pt c1 c2).congr fun t ht => d1021_contactB S (hmem ht)
  refine ⟨h0, S.h1, hφ, hφψ, hψ, S.isCapθ_fiveCap, hcA, hcB, ⟨_, hZ, hpw.1, hpw.2⟩,
    by rw [d1021_armF S (mem le_rfl h0.le), fivePhaseArm_zero hφ.le],
    by rw [d1021_armG S (mem h0.le le_rfl), sub_self, fivePhaseArm_zero hφ.le],
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  -- phase I
  · exact d1021_densA S le_rfl (by linarith) fun t ht => by rw [rhoA, if_pos ht.2.le]
  · exact d1021_densB S le_rfl (by linarith) fun t ht => S.rhoA_of_V (by linarith [ht.2])
  -- phase II
  · refine d1021_densA S hφ.le (by linarith) fun t ht => ?_
    rw [S.rhoA_of_mid ht.1 (by linarith [ht.2]), hGt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  · refine d1021_densB S hφ.le (by linarith) fun t ht => ?_
    rw [S.rhoA_of_IV (by linarith [ht.2]) (by linarith [ht.1]),
      hFt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  -- phase III
  · refine d1021_densA S (by linarith) (by linarith) fun t ht => ?_
    rw [S.rhoA_of_mid (by linarith [ht.1]) ht.2.le,
      hGt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  · refine d1021_densB S (by linarith) (by linarith) fun t ht => ?_
    rw [S.rhoA_of_mid (by linarith [ht.2]) (by linarith [ht.1]),
      hFt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  -- phase IV
  · refine d1021_densA S (by linarith) (by linarith) fun t ht => ?_
    rw [S.rhoA_of_IV ht.1 ht.2.le, hGt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  · refine d1021_densB S (by linarith) (by linarith) fun t ht => ?_
    rw [S.rhoA_of_mid (by linarith [ht.2]) (by linarith [ht.1]),
      hFt (mem (by linarith [ht.1]) (by linarith [ht.2]))]
  -- phase V
  · exact d1021_densA S (by linarith) le_rfl fun t ht => S.rhoA_of_V ht.1
  · exact d1021_densB S (by linarith) le_rfl fun t ht => by
      rw [rhoA, if_pos (by linarith [ht.1])]


end D1021Ex

/-- **Definition 10.2.1 and Theorem 10.6.4 are not vacuous**: for `φ* < θ ≤ π/2`, with
`(φ, ψ, λ) = fivePhaseConstants θ` (Theorem 10.5.1), the spec-frame cap `fiveCap θ φ ψ λ` is a
five-phase cap with parameters `(φ, ψ)` (Definition 10.2.1), `λ = lamOf θ φ ψ`, and it solves the
matching equation (10.3) `q_K(φ) = E_B^K(θ − ψ)`; its outer corner is `y(0) = (τ, 1)`. -/
theorem exists_fivePhaseCap_matching {θ : ℝ} (h0 : φStar < θ) (h1 : θ ≤ π / 2) :
    IsFivePhaseCap θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
        (Acute.fiveCap θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
          (fivePhaseConstants θ).2.2) ∧
      (fivePhaseConstants θ).2.2 =
        lamOf θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 ∧
      Acute.innerC θ (Acute.fiveCap θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
          (fivePhaseConstants θ).2.2) (fivePhaseConstants θ).1 =
        fiveTailB θ (Acute.fiveCap θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
          (fivePhaseConstants θ).2.2) (θ - (fivePhaseConstants θ).2.1) := by
  have hc := (prop1052_matching h0 h1).2
  have hpos : 0 < φStar := φStar_pos acuteParameters
  have S : RA.Setup θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 :=
    ⟨by linarith, h1, acuteParameters.admissible θ h0 h1 _ _ _ hc⟩
  have hK := isFivePhaseCap_fiveCap S
  have hlam : (fivePhaseConstants θ).2.2 =
      lamOf θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1 :=
    (junction_iff S.h0 S.h1 S.φpos S.φψ S.ψθ).1 S.junction
  refine ⟨hK, hlam, ?_⟩
  have hM := (hK.matching_iff).2
  rw [← hlam] at hM
  exact hM S.spec.2.2.2.2.2.2


end AngledSofa.Paper
