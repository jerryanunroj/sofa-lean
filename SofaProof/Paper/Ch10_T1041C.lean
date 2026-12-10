import SofaProof.Paper.Ch10_P1052E
import SofaProof.Obtuse.PatternI.W2092Struct
import SofaProof.Acute.Thm1041Max
import SofaProof.Acute.FiveContactBalance
import SofaProof.Acute.FiveQValue
import SofaProof.Acute.Triples
import SofaProof.Acute.AleQ
import SofaProof.Acute.Lem952
import SofaProof.Acute.Lem953
import SofaProof.Acute.BalCrit
import SofaProof.Acute.Conc96Quad

/-!
# Theorem 10.4.1: the conditional form and its "Consequently" clause

**Theorem 10.4.1.** Let `(φ, ψ)` solve (10.3), let `K` be the five-phase cap, and suppose
(S1)–(S4). Then `(K, B_K, D_K)` maximizes `Q_θ` on `L_θ`, and `Q_θ(K, B_K, D_K) = |G_θ|`.
Consequently every `K′ ∈ K^i_θ` with `N(K′) ⊆ K′` has `A(K′) ≤ |G_θ|`.

The repository states Theorem 10.4.1 as `Acute.Thm1041Max` and `Acute.Thm1041Value` for the
spec-frame cap at the solution of Theorem 10.5.1 (`φ* < θ ≤ π/2`), with (S1)–(S4) verified in
Section 10.6. This file proves the printed **conditional** form:

* `T1041Cond θ φ ψ K`: the hypotheses (S1)–(S4), as printed:
  (S1) `f, g ≥ τ` on `[0, θ]` and `f, g > τ` on `(0, θ)`;
  (S2) `g ≤ τ + s` on phase IV, `[θ − ψ, θ − φ]`;
  (S3) `N(K) ⊆ K`;
  (S4) `K` satisfies (W), and (W-bal) `H(θ) > (2 + cos χ)/sin χ` holds.
* `theorem1041_cond`: for every `0 < θ ≤ π/2`, every five-phase cap `K` with parameters `(φ, ψ)`
  (Definition 10.2.1, `IsFivePhaseCap`, in any horizontal position) at which the matching
  equation holds, and (S1)–(S4): `(K, B_K, D_K) ∈ L_θ`, it maximizes `Q_θ` on `L_θ`,
  `Q_θ(K, B_K, D_K) = |G_θ|` with `G_θ = K ∖ N(K)` (also `= |fivePhaseSofa θ φ ψ λ|`), and
  every `K′ ∈ K^i_θ` with `N(K′) ⊆ K′` has `A(K′) ≤ |G_θ|` (the "Consequently" clause).
* `theorem1041_consequently`: the "Consequently" clause alone.

"`(φ, ψ)` solves (10.3)" is stated at the level of the cap, as in `theorem1064_cap`: the left end
`q_K(φ)` of the core is the start `E_B(θ − ψ)` of the B-tail (`innerC θ K φ = fiveTailB θ K
(θ − ψ)`). By `IsFivePhaseCap.matching_iff` this is the matching equation of the arm.

## Method

By `IsFivePhaseCap.eq_image_fiveCap`, `K` is the horizontal translate `K₀ + T` of the spec-frame
cap `K₀ = fiveCap θ φ ψ λ`, and the matching equation gives `FiveSofa.RA.Setup` for `K₀`
(`IsFivePhaseCap.setup_of_matching`). (S3) gives the height bound `FiveHeight` (a wedge point
above the strip would lie in `N(K) ⊆ K`), so the Section 10.6 results for `K₀` apply: `K₀` is an
injective cap, `N(K₀) ⊆ K₀`, the tails and the contact balance of Corollary 9.6.6
(`contactBalance_of`) and `Q_θ(K₀, B_{K₀}, D_{K₀}) = A(K₀)` (`qValue_of`). (S4) gives (W) for
`K₀`. We transport the contact balance to `K` (the vertices, `y`, `q_K`, `B_K`, `D_K` move with the
translation; `σ_K`, the arms and the contact sums do not), so the Chapter 9 criterion
(`ch9BalanceCriterion_of`) applies to `K` itself; applying it to `K` and to `K₀` gives
`Q_θ(K, B_K, D_K) = Q_θ(K₀, B_{K₀}, D_{K₀})`. The "Consequently" clause is Theorems 9.4.7 and
9.5.4.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology FivePhase FiveSofa
open scoped RealInnerProductSpace ENNReal

open AngledSofa.Obtuse.PatternI (wedgeS_translate mem_image_add_iff)
open AngledSofa.Obtuse.PatternI.Ch19T1962 (innerC_translate)

/-! ## Translation invariance -/

section Translate

variable {θ φ : ℝ} {K B D : Set ℝ²}

/-- The surface area measure is invariant under translation. -/
theorem t1041c_sigmaK_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) :
    sigmaK ((· + q) '' K) = sigmaK K := by
  have hK' := hK.image (continuous_add_const q)
  have hne' : ((· + q) '' K).Nonempty := hne.image _
  refine Measure.ext_of_Ioc' _ _ (fun a b _ => sigmaK_Ioc_ne_top hK' hne' a b) fun a b _ => ?_
  rw [sigmaK_Ioc hK' hne', sigmaK_Ioc hK hne, p1052e_arcFn_translate hK hne,
    p1052e_arcFn_translate hK hne]
  congr 1
  ring

theorem t1041c_armFp_translate (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (q : ℝ²)
    (t : ℝ) : Acute.armFp θ ((· + q) '' K) t = Acute.armFp θ K t := by
  unfold Acute.armFp
  rw [t813cap_outerC_translate hK hne hs, p1052e_vtxP_translate hK hne, add_sub_add_right_eq_sub]

theorem t1041c_armGp_translate (hK : IsCompact K) (hne : K.Nonempty) (hs : sin θ ≠ 0) (q : ℝ²)
    (t : ℝ) : Acute.armGp θ ((· + q) '' K) t = Acute.armGp θ K t := by
  unfold Acute.armGp
  rw [t813cap_outerC_translate hK hne hs, p1052e_vtxP_translate hK hne, add_sub_add_right_eq_sub]

theorem t1041c_Bcut_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) :
    Acute.Bcut θ φ ((· + q) '' K) = (· + q) '' Acute.Bcut θ φ K := by
  ext p
  rw [mem_image_add_iff]
  simp only [Acute.Bcut, Acute.hpB, mem_inter_iff, mem_iInter₂, mem_ofPred_eq, mem_image_add_iff,
    supportFn_translate hK hne, inner_sub_left]
  refine and_congr Iff.rfl (forall₂_congr fun t _ => ?_)
  constructor <;> intro h <;> linarith

theorem t1041c_Dcut_translate (hK : IsCompact K) (hne : K.Nonempty) (q : ℝ²) :
    Acute.Dcut θ φ ((· + q) '' K) = (· + q) '' Acute.Dcut θ φ K := by
  ext p
  rw [mem_image_add_iff]
  simp only [Acute.Dcut, Acute.hpD, mem_inter_iff, mem_iInter₂, mem_ofPred_eq, mem_image_add_iff,
    supportFn_translate hK hne, inner_sub_left]
  refine and_congr Iff.rfl (forall₂_congr fun t _ => ?_)
  constructor <;> intro h <;> linarith

/-- The contact sums `h_K(x) + h_B(x + π)` are invariant under a common translation. -/
theorem t1041c_contactSum_translate (hK : IsCompact K) (hne : K.Nonempty) (hB : IsCompact B)
    (hBne : B.Nonempty) (q : ℝ²) (x : ℝ) :
    supportFn ((· + q) '' K) x + supportFn ((· + q) '' B) (x + π) =
      supportFn K x + supportFn B (x + π) := by
  rw [supportFn_translate hK hne, supportFn_translate hB hBne, u_add_pi, inner_neg_right]
  ring

/-- The hypotheses of Corollary 9.6.6 are invariant under a common translation. -/
theorem t1041c_contactBalance_translate (hs : sin θ ≠ 0) (hK : IsCompact K) (hne : K.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) (hD : IsCompact D) (hDne : D.Nonempty) (q : ℝ²)
    (h : Acute.ContactBalance θ φ K B D) :
    Acute.ContactBalance θ φ ((· + q) '' K) ((· + q) '' B) ((· + q) '' D) := by
  have eK := t1041c_sigmaK_translate hK hne q
  have eB := t1041c_sigmaK_translate hB hBne q
  have eD := t1041c_sigmaK_translate hD hDne q
  have eF : Acute.capArmF θ ((· + q) '' K) = Acute.capArmF θ K := funext fun t => by
    unfold Acute.capArmF; rw [t1041c_armFp_translate hK hne hs]
  have eG : Acute.capArmG θ ((· + q) '' K) = Acute.capArmG θ K := funext fun t => by
    unfold Acute.capArmG; rw [t1041c_armGp_translate hK hne hs]
  have eAl : Acute.sigAl θ ((· + q) '' K) = Acute.sigAl θ K := by unfold Acute.sigAl; rw [eK]
  have eBe : Acute.sigBe θ ((· + q) '' K) = Acute.sigBe θ K := by unfold Acute.sigBe; rw [eK]
  have eSB : Acute.brSigB θ φ ((· + q) '' B) = Acute.brSigB θ φ B := by
    unfold Acute.brSigB; rw [eB]
  have eSD : Acute.brSigD θ φ ((· + q) '' D) = Acute.brSigD θ φ D := by
    unfold Acute.brSigD; rw [eD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p1052e_vtxP_translate hB hBne, innerC_translate hK hne hs, h.joinB]
  · rw [p1052e_vtxM_translate hD hDne, innerC_translate hK hne hs, h.joinD]
  · rw [eK]; exact h.noAtom_left
  · rw [eK]; exact h.noAtom_right
  · rw [eAl, eG, eSB]; exact h.balance_al
  · rw [eBe, eF, eSD]; exact h.balance_be
  · rw [eSB]
    filter_upwards [h.contactB] with t ht
    rw [t1041c_contactSum_translate hK hne hB hBne]; exact ht
  · rw [eSD]
    filter_upwards [h.contactD] with t ht
    rw [t1041c_contactSum_translate hK hne hD hDne]; exact ht

theorem t1041c_mem_fan (p : ℝ²) : p ∈ Acute.fanθ θ θ ↔ 0 ≤ p 1 := by
  simp only [Acute.fanθ, mem_ofPred_eq, Acute.al_self, p1052e_inner_u, cos_pi_div_two,
    sin_pi_div_two, mul_zero, mul_one, zero_add, and_self]

/-- The niche moves with a horizontal translation. -/
theorem t1041c_niche_translate (hK : IsCompact K) (hne : K.Nonempty) {q : ℝ²} (hq : q 1 = 0) :
    Acute.nicheθ θ θ ((· + q) '' K) = (· + q) '' Acute.nicheθ θ θ K := by
  ext p
  rw [mem_image_add_iff]
  simp only [Acute.nicheθ, mem_inter_iff, t1041c_mem_fan, mem_iUnion₂, exists_prop,
    wedgeS_translate hK hne q, mem_image_add_iff, PiLp.sub_apply, hq, sub_zero]

/-- The width condition (W) is invariant under horizontal translations. -/
theorem t1041c_width_translate (hK : IsCompact K) (hne : K.Nonempty) {q : ℝ²} (hq : q 1 = 0) :
    Acute.WidthCond θ φ ((· + q) '' K) ↔ Acute.WidthCond θ φ K := by
  have e : ⟪q, u (Acute.al θ φ)⟫ + ⟪q, u (Acute.be (θ - φ))⟫ = 0 := by
    rw [p1052e_inner_u, p1052e_inner_u, hq]
    simp only [Acute.al, Acute.be]
    rw [show φ + (π / 2 - θ) = (φ - θ) + π / 2 by ring, cos_add_pi_div_two, cos_add_pi_div_two,
      ← neg_sub θ φ, sin_neg]
    ring
  unfold Acute.WidthCond
  rw [supportFn_translate hK hne, supportFn_translate hK hne]
  constructor <;> intro h <;> linarith

end Translate

/-! ## (S3) gives the height bound -/

/-- If `N(K) ⊆ K` (the first sentence of (S3)), then the core of the five-phase cap stays in the
strip: `FiveHeight`. A core point above height `1` would be the corner of a wedge whose points
just above it lie in `N(K)`, hence in `K`, above the strip. -/
theorem t1041c_fiveHeight {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K)
    (hN : Acute.nicheθ θ θ K ⊆ K) : FiveHeight θ φ ψ (lamOf θ φ ψ) := by
  intro t ht
  have hs := hK.sin_pos
  have hc : 1 + cos θ ≠ 0 := by have := hK.cos_nonneg; linarith
  have hφ := hK.hφ
  have htI : t ∈ Icc 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htO : t ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hq : Acute.innerC θ K t 1 = innerCorner θ (fivePhaseArm θ φ ψ (lamOf θ φ ψ)) t 1 := by
    rw [hK.innerC_eq htI, innerCorner_eq_pt]
    simp [FiveSofa.pt_one]
  rw [← hq]
  by_contra hlt
  push Not at hlt
  set c := Acute.innerC θ K t 1 with hcdef
  set ε := (c - 1) / 4 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set p := Acute.innerC θ K t + ε • (-v (Acute.al θ t)) + ε • v (Acute.be t) with hpdef
  have hpW : p ∈ Acute.wedgeS θ K t := (Acute.mem_wedgeS_iff_cone hs hc).2 ⟨ε, ε, hε, hε, rfl⟩
  have hp1 : p 1 = c + ε * (-(cos (Acute.al θ t)) + cos (Acute.be t)) := by
    simp [hpdef, hcdef, Sofa.v]; ring
  have hb : -2 ≤ -(cos (Acute.al θ t)) + cos (Acute.be t) := by
    linarith [neg_one_le_cos (Acute.be t), cos_le_one (Acute.al θ t)]
  have hp1' : 1 < p 1 := by rw [hp1]; nlinarith
  have hpN : p ∈ Acute.nicheθ θ θ K :=
    ⟨(t1041c_mem_fan p).2 (by linarith), mem_iUnion₂.2 ⟨t, htO, hpW⟩⟩
  have := le_supportFn hK.cap.isCompact (hN hpN) (π / 2)
  rw [hK.cap.supp_top, p1052e_inner_u, cos_pi_div_two, sin_pi_div_two] at this
  linarith

/-! ## Theorem 10.4.1 -/

/-- **(S1)–(S4) of Theorem 10.4.1**, as printed, for a five-phase cap `K` with parameters
`(φ, ψ)` (`f = fiveArmF`, `g = fiveArmG`, `τ = tan(θ/2)`, `s = sin θ`, `χ = θ − φ`):

* (S1) `f, g ≥ τ` on `[0, θ]` and `f, g > τ` on `(0, θ)` (the printed consequences, `ρ_α, ρ_β ≥ 0`
  and the injectivity condition, are proved, not assumed);
* (S2) `g ≤ τ + s` on phase IV (`[θ − ψ, θ − φ]`);
* (S3) the niche is contained in `K` (the printed description of the niche and of the arcs of
  `B_K`, `D_K` is proved, not assumed: `FiveSofa.RA.Setup.fiveTailData`);
* (S4) `K` satisfies (W), and (W-bal) `H(θ) > (2 + cos χ)/sin χ` holds. -/
structure T1041Cond (θ φ ψ : ℝ) (K : Set ℝ²) : Prop where
  s1_ge : ∀ t ∈ Icc 0 θ, tan (θ / 2) ≤ fiveArmF θ K t ∧ tan (θ / 2) ≤ fiveArmG θ K t
  s1_gt : ∀ t ∈ Ioo 0 θ, tan (θ / 2) < fiveArmF θ K t ∧ tan (θ / 2) < fiveArmG θ K t
  s2 : ∀ t ∈ Icc (θ - ψ) (θ - φ), fiveArmG θ K t ≤ tan (θ / 2) + sin θ
  s3 : Acute.nicheθ θ θ K ⊆ K
  s4_W : Acute.WidthCond θ φ K
  s4_Wbal : (2 + cos (θ - φ)) / sin (θ - φ) < Acute.hammersleyH θ

/-- **Theorem 10.4.1**, the conditional form, as printed. Let `0 < θ ≤ π/2`, let `K` be a
five-phase cap with parameters `(φ, ψ)` (in any horizontal position) at which the matching
equation (10.3) holds, and suppose (S1)–(S4). Then `(K, B_K, D_K) ∈ L_θ` maximizes `Q_θ` on
`L_θ`, and `Q_θ(K, B_K, D_K) = |G_θ|` with `G_θ = K ∖ N(K)`; `|G_θ|` is also the area of the
spec-frame sofa `fivePhaseSofa θ φ ψ λ`. Consequently every `K′ ∈ K^i_θ` with `N(K′) ⊆ K′` has
`A(K′) ≤ |G_θ|`. -/
theorem theorem1041_cond {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K)
    (hM : Acute.innerC θ K φ = fiveTailB θ K (θ - ψ)) (hS : T1041Cond θ φ ψ K) :
    Acute.InTriples θ φ K (Acute.Bcut θ φ K) (Acute.Dcut θ φ K) ∧
    (∀ K' B' D' : Set ℝ², Acute.InTriples θ φ K' B' D' →
      Acute.Qθ θ φ K' B' D' ≤ Acute.Qθ θ φ K (Acute.Bcut θ φ K) (Acute.Dcut θ φ K)) ∧
    Acute.Qθ θ φ K (Acute.Bcut θ φ K) (Acute.Dcut θ φ K) =
      (volume (K \ Acute.nicheθ θ θ K)).toReal ∧
    (volume (K \ Acute.nicheθ θ θ K)).toReal =
      (volume (fivePhaseSofa θ φ ψ (lamOf θ φ ψ))).toReal ∧
    ∀ K' : Set ℝ², Acute.IsInjCapθ θ φ K' → Acute.nicheθ θ θ K' ⊆ K' →
      Acute.areaθ θ θ K' ≤ (volume (K \ Acute.nicheθ θ θ K)).toReal := by
  have h0 := hK.h0
  have h1 := hK.h1
  have hφ := hK.hφ
  have hφθ : φ < θ / 2 := by linarith [hK.hφψ, hK.hψ]
  have hs := hK.sin_pos.ne'
  have S := hK.setup_of_matching hM
  have hH := t1041c_fiveHeight hK hS.s3
  set K0 := Acute.fiveCap θ φ ψ (lamOf θ φ ψ) with hK0
  have hc0 : IsCompact K0 := S.isCompact_fiveCap
  have hne0 : K0.Nonempty := S.fiveCap_nonempty
  obtain ⟨T, hT⟩ : ∃ T : ℝ², T = FiveSofa.pt (fiveShift θ K) 0 := ⟨_, rfl⟩
  have hT1 : T 1 = 0 := by rw [hT, FiveSofa.pt_one]
  have hKe : K = (· + T) '' K0 := by rw [hT]; exact hK.eq_image_fiveCap
  -- the spec-frame cap `K₀`
  have TD := S.fiveTailData hH
  have CB0 := S.contactBalance_of TD
  have w0 : Acute.WidthCond θ φ K0 := by
    have := hS.s4_W
    rw [hKe] at this
    exact (t1041c_width_translate hc0 hne0 hT1).1 this
  have inj0 : Acute.IsInjCapθ θ φ K0 := ⟨S.isCapθ_fiveCap, S.injCond, w0⟩
  have Tr0 := Acute.thm947 θ φ K0 h0 h1 hφ hφθ inj0 (S.niche_subset hH)
  -- the cap `K`
  have injK : Acute.IsInjCapθ θ φ K := by
    refine ⟨hK.cap, ⟨fun x hx => ?_, fun t ht => ?_, fun t ht => ?_⟩, hS.s4_W⟩
    · rw [hKe, t1041c_sigmaK_translate hc0 hne0]
      exact S.injCond.noAtoms x hx
    · rw [← fiveArmF_of_lt K ht.2]; exact (hS.s1_gt t ht).1
    · rw [← fiveArmG_of_lt K ht.2]; exact (hS.s1_gt t ht).2
  have TrK := Acute.thm947 θ φ K h0 h1 hφ hφθ injK hS.s3
  have CBK : Acute.ContactBalance θ φ K (Acute.Bcut θ φ K) (Acute.Dcut θ φ K) := by
    rw [hKe, t1041c_Bcut_translate hc0 hne0, t1041c_Dcut_translate hc0 hne0]
    exact t1041c_contactBalance_translate hs hc0 hne0 Tr0.body_B.isCompact Tr0.body_B.nonempty
      Tr0.body_D.isCompact Tr0.body_D.nonempty T CB0
  -- the Chapter 9 criterion, applied to `K` and to `K₀`
  have crit := Acute.ch9BalanceCriterion_of Acute.Conc96.thm964Prop965
  have hmax := crit θ φ K _ _ h0 h1 hφ hφθ TrK CBK
  have hmax0 := crit θ φ K0 _ _ h0 h1 hφ hφθ Tr0 CB0
  have hQ : Acute.Qθ θ φ K (Acute.Bcut θ φ K) (Acute.Dcut θ φ K) =
      Acute.Qθ θ φ K0 (Acute.Bcut θ φ K0) (Acute.Dcut θ φ K0) :=
    le_antisymm (hmax0 _ _ _ TrK) (hmax _ _ _ Tr0)
  -- the value
  have hN : Acute.nicheθ θ θ K = (· + T) '' Acute.nicheθ θ θ K0 := by
    rw [hKe]; exact t1041c_niche_translate hc0 hne0 hT1
  have hG : K \ Acute.nicheθ θ θ K = (· + T) '' fivePhaseSofa θ φ ψ (lamOf θ φ ψ) := by
    rw [hN, S.fivePhaseSofa_eq, image_sdiff (add_left_injective T), ← hKe]
  have hvol : (volume (K \ Acute.nicheθ θ θ K)).toReal =
      (volume (fivePhaseSofa θ φ ψ (lamOf θ φ ψ))).toReal := by
    rw [hG, t813cap_volume_translate]
  have hval : Acute.Qθ θ φ K (Acute.Bcut θ φ K) (Acute.Dcut θ φ K) =
      (volume (K \ Acute.nicheθ θ θ K)).toReal := by
    rw [hQ, S.qValue_of TD hH, S.areaθ_fiveCap hH, hvol]
  refine ⟨TrK, hmax, hval, hvol, fun K' hK' hN' => ?_⟩
  calc Acute.areaθ θ θ K'
      ≤ Acute.Qθ θ φ K' (Acute.Bcut θ φ K') (Acute.Dcut θ φ K') :=
        Acute.thm954_of Acute.Tails.lemma952R Acute.Tails.lemma952L Acute.Core.lemma953
          θ φ K' h0 h1 hφ hφθ hK' hN'
    _ ≤ _ := hmax _ _ _ (Acute.thm947 θ φ K' h0 h1 hφ hφθ hK' hN')
    _ = _ := hval

/-- **Theorem 10.4.1, the "Consequently" clause**: under the hypotheses of Theorem 10.4.1, every
`K′ ∈ K^i_θ` with `N(K′) ⊆ K′` has `A(K′) ≤ |G_θ|`, `G_θ = K ∖ N(K)`. -/
theorem theorem1041_consequently {θ φ ψ : ℝ} {K : Set ℝ²} (hK : IsFivePhaseCap θ φ ψ K)
    (hM : Acute.innerC θ K φ = fiveTailB θ K (θ - ψ)) (hS : T1041Cond θ φ ψ K) :
    ∀ K' : Set ℝ², Acute.IsInjCapθ θ φ K' → Acute.nicheθ θ θ K' ⊆ K' →
      Acute.areaθ θ θ K' ≤ (volume (K \ Acute.nicheθ θ θ K)).toReal :=
  (theorem1041_cond hK hM hS).2.2.2.2

end AngledSofa.Paper
