import SofaProof.Acute.UniqTools
import SofaProof.Acute.RotationCorner
import SofaProof.Acute.RotationHammersley
import SofaProof.Obtuse.Classify

/-!
# The rotation step of the uniqueness proof (Sections 12.2 and 12.3)

* `IsMaxCapθ`: **Definition 12.2.1**, a maximizing ω-cap (`A(K) = µ_ω`). We state it as
  "`A(K') ≤ A(K)` for every ω-cap `K'`", which is equivalent since `µ_ω` is the supremum.
* `Thm1231Side`: the named input for the second side-length bound of **Theorem 12.3.1**
  (`σ_{K*}({π/2}) ≥ w°_{K*}` for every maximizing ω-cap with `ω < θ`), in the segment form of
  Theorem 11.2.2 (`IsBalancedMaxCapθ.mem_top_segment`).
* `lemma1222c`: **Lemma 12.2.2(c)**. The cap of a sofa rotating by `ω` in standard position with
  `|S| = µ(θ)` is a maximizer with `A(K) = µ(θ)`, `N(K) ⊆ K` and `S ⊆ K ∖ N(K)`.
* `IsMaxCapθ.image_mirrorθ`: **Lemma 12.2.2(b)**.
* `corner_of_side`: the corner lemma (Theorem 11.2.3) for any ω-cap containing its niche that
  satisfies the side-length bound, in place of a balanced maximum cap.
* `cor1233`: **Corollary 12.3.3** (the rotation step), from `Thm1231Side`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ ω : ℝ} {K : Set ℝ²}

/-! ## Maximizers (Section 12.2.1) -/

/-- **Definition 12.2.1.** An ω-cap `K` is a *maximizer* if `A(K) = µ_ω = sup {A(K') : K' ∈ K_ω}`,
that is, if `A(K') ≤ A(K)` for every ω-cap `K'`. -/
def IsMaxCapθ (θ ω : ℝ) (K : Set ℝ²) : Prop :=
  IsCapθ θ ω K ∧ ∀ K', IsCapθ θ ω K' → areaθ θ ω K' ≤ areaθ θ ω K

/-- **Lemma 12.2.2(b).** The mirror image `RK` of a maximizer is a maximizer. -/
theorem IsMaxCapθ.image_mirrorθ (hK : IsMaxCapθ θ ω K) : IsMaxCapθ θ ω (mirrorθ θ ω '' K) :=
  ⟨hK.1.image_mirrorθ, fun K' hK' => by rw [areaθ_mirrorθ]; exact hK.2 K' hK'⟩

/-- **Theorem 12.3.1** (second side-length bound, the named input of this file). For
`0 < ω < θ ≤ π/2`, every maximizing ω-cap `K*` satisfies `σ_{K*}({π/2}) ≥ w°_{K*}`. We state it
in the segment form of Theorem 11.2.2 (`IsBalancedMaxCapθ.mem_top_segment`): the top edge of
`K*` reaches the abscissa `tan(ε/2) − g` whenever `g ≥ 0` is below every gap `w_{K*}(t)`,
`0 < t < ω`. The paper proves it for every maximizer, by the penalized selection of
Lemma 12.2.3 and the total defect estimate of Proposition 12.2.4; we only use it for maximizers
that contain their niche. -/
def Thm1231Side : Prop :=
  ∀ θ ω (K : Set ℝ²), Setup θ ω → ω < θ → IsMaxCapθ θ ω K → nicheθ θ ω K ⊆ K →
    ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) → pt (tan ((θ - ω) / 2) - g) 1 ∈ K

/-- `H(θ) ≤ µ(θ)` in real form (Lemma 5.6.1), when `µ(θ)` is finite. -/
theorem hammersleyH_le_toReal (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hfin : sofaConstant θ ≠ ⊤) :
    hammersleyH θ ≤ (sofaConstant θ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (lemma561_of lemma561Cap θ hθ0 hθ1)

/-- **Lemma 12.2.2(a)**, upper bound: `µ_ω ≤ µ(θ)`, i.e. `A(K) ≤ µ(θ)` for every ω-cap, for
`0 < ω < θ` (by Theorems 6.6.3 and 11.2.3) and for `ω = θ` (by Theorem 11.3.1). -/
theorem areaθ_le_toReal_sofaConstant (hs : Setup θ ω) (hfin : sofaConstant θ ≠ ⊤)
    {K' : Set ℝ²} (hK' : IsCapθ θ ω K') : areaθ θ ω K' ≤ (sofaConstant θ).toReal := by
  have hsθ : Setup θ θ := ⟨hs.θ_pos, hs.θ_le, hs.θ_pos, le_rfl⟩
  obtain ⟨B, hB⟩ := thm663a θ ω hs
  refine (thm663c θ ω B K' hs hB hK').trans ?_
  rcases eq_or_lt_of_le hs.ω_le with heq | hlt
  · rw [heq] at hB ⊢
    have h := thm1131_of' Obtuse.lem321 lemma561Cap cornerStep θ B hs.θ_pos hs.θ_le hB
    rw [h, ENNReal.toReal_ofReal]
    obtain ⟨hstd, -, -, hvol⟩ := thm555a θ θ B hsθ hB.1 (thm663b θ θ B hsθ hB)
    rw [← hvol]; exact ENNReal.toReal_nonneg
  · -- `H(θ) ≤ A(B)`: compare `B` with the cap of the Hammersley sofa
    obtain ⟨KH, hKH, -, hAH⟩ := lemma561Cap θ hs.θ_pos hs.θ_le
    by_cases hHB : hammersleyH θ ≤ areaθ θ ω B
    · obtain ⟨S', hS', hBS'⟩ := cornerStep θ ω B hs.ω_pos hlt hs.θ_le hB hHB
      exact hBS'.trans (ENNReal.toReal_mono hfin (hS'.volume_le_sofaConstant hsθ))
    · push Not at hHB
      exact hHB.le.trans (hammersleyH_le_toReal hs.θ_pos hs.θ_le hfin)

/-- **Lemma 12.2.2(c).** Let `S` be a sofa rotating by `ω` in standard position with
`|S| = µ(θ)`. Then its cap `K = C(S)` is a maximizer, `A(K) = µ(θ)`, `N(K) ⊆ K` and
`S ⊆ K ∖ N(K)`. -/
theorem lemma1222c (hs : Setup θ ω) {S : Set ℝ²} (hS : IsStdSofa θ ω S)
    (hvol : volume S = sofaConstant θ) :
    IsMaxCapθ θ ω (capOf θ ω S) ∧ areaθ θ ω (capOf θ ω S) = (sofaConstant θ).toReal ∧
      nicheθ θ ω (capOf θ ω S) ⊆ capOf θ ω S ∧
      S ⊆ capOf θ ω S \ nicheθ θ ω (capOf θ ω S) := by
  have hfin : sofaConstant θ ≠ ⊤ := hvol ▸ hS.isCompact.measure_lt_top.ne
  have hK := thm534 θ ω S hs hS
  obtain ⟨hN, hSK, hA⟩ := thm555b θ ω S hs hS
  rw [hvol] at hA
  have hup := fun K' (hK' : IsCapθ θ ω K') => areaθ_le_toReal_sofaConstant hs hfin hK'
  exact ⟨⟨hK, fun K' hK' => (hup K' hK').trans hA⟩, le_antisymm (hup _ hK) hA, hN, hSK⟩

/-! ## The corner lemma for caps satisfying the side-length bound -/

/-- **Theorem 11.2.3** (with `m = H(θ)`) for an ω-cap `K` containing its niche whose top edge
satisfies the side-length bound of Theorem 11.2.2 (supplied for maximizers by Theorem 12.3.1),
normalized by `(V_R(RK))_1 ≤ (V_R(K))_1`: the rotated copy `R_ε (K ∖ N(K))`, `ε = θ − ω`, is a
sofa rotating by `θ` in standard position. The proof is that of `corner_main`. -/
theorem corner_of_side (hs : Setup θ ω) (hlt : ω < θ) (hcap : IsCapθ θ ω K)
    (hN : nicheθ θ ω K ⊆ K)
    (hside : ∀ g : ℝ, 0 ≤ g → (∀ t ∈ Ioo 0 ω, g ≤ gapWθ θ K t) →
      pt (tan ((θ - ω) / 2) - g) 1 ∈ K)
    (hm : hammersleyH θ ≤ areaθ θ ω K)
    (hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0) :
    IsStdSofa θ θ (rot (θ - ω) '' (K \ nicheθ θ ω K)) := by
  have hpi := pi_gt_three
  obtain ⟨hstd, -, -, hvol⟩ := thm555a θ ω K hs hcap hN
  have hε0 : 0 < θ - ω := by linarith
  have hc : 0 < cos (θ - ω) := hs.cos_ε_pos
  have hτs := tan_half_mul_sin (φ := θ - ω) (by linarith) (by linarith [hs.θ_lt_pi, hs.ω_pos])
  have hX1 := hcap.cornerR_mul_sin_le hs
  have hAK : areaθ θ ω K ≤ (volume K).toReal := by
    rw [areaθ]; linarith [ENNReal.toReal_nonneg (a := volume (nicheθ θ ω K))]
  have hA := hcap.toReal_volume_le_areaA hs hlt hX
  have hd1 : (cornerR θ K 0 - tan ((θ - ω) / 2)) * tan (θ - ω) ≤ 1 := by
    rw [tan_eq_sin_div_cos (θ - ω), ← mul_div_assoc, div_le_one hc]; nlinarith
  obtain ⟨h2ε, t, ht0, htε, hα, hβ⟩ := corner_time hε0 (by linarith [hs.ω_pos]) hs.θ_le
    (two_div_sin_le_hammersleyH hs.θ_pos hs.θ_le) (two_lt_hammersleyH hs.θ_pos hs.θ_le) hd1
    (by linarith)
  have htω : t < ω := by linarith
  have hP1 := hside _ (Real.sqrt_nonneg _) (fun t' ht' => hcap.chord_le_gapWθ hs hlt ht')
  have hcut : ∀ p ∈ K \ nicheθ θ ω K,
      1 - cos (θ - ω) ≤ p 0 * sin (θ - ω) + p 1 * cos (θ - ω) + p 1 := by
    intro p ⟨hpK, hpN⟩
    by_contra hlt'
    push Not at hlt'
    obtain ⟨⟨h1, -⟩, h3, -⟩ := hcap.subset_Pθ hpK
    rw [inner_u_al] at h3
    exact hpN (hcap.mem_nicheθ_of_tri hs hlt ht0 htε htω hP1 hα hβ h1 h3 hlt')
  exact isStdSofa_rot_image hs hlt hstd hcut

/-! ## Corollary 12.3.3 -/

theorem mirrorθ_injective (θ ω : ℝ) : Function.Injective (mirrorθ θ ω) :=
  Function.LeftInverse.injective (g := mirrorθ θ ω) fun p => mirrorθ_mirrorθ θ ω p

/-- **Corollary 12.3.3** (the rotation step). Let `0 < ω < θ ≤ π/2` and let `S` be a sofa
rotating by `ω` in standard position with `|S| = µ(θ)`. Then a rigid motion `g` (the rotation
`R_ε`, `ε = θ − ω`, possibly preceded by the reflection `R`) carries `S` into a sofa rotating by
`θ` in standard position. (The paper's further translation and Lemma 12.2.2(c) at `ω = θ` are
applied in `UniqMain`.) -/
theorem cor1233 (h1231 : Thm1231Side) (hs : Setup θ ω) (hlt : ω < θ) {S : Set ℝ²}
    (hS : IsStdSofa θ ω S) (hvol : volume S = sofaConstant θ) :
    ∃ (g : E(2)) (T : Set ℝ²), IsStdSofa θ θ T ∧ g '' S ⊆ T := by
  have hfin : sofaConstant θ ≠ ⊤ := hvol ▸ hS.isCompact.measure_lt_top.ne
  have hH := hammersleyH_le_toReal hs.θ_pos hs.θ_le hfin
  obtain ⟨hmax, hA, hN, hSK⟩ := lemma1222c hs hS hvol
  set K := capOf θ ω S with hKdef
  by_cases hX : cornerR θ (mirrorθ θ ω '' K) 0 ≤ cornerR θ K 0
  · refine ⟨e2Rot (θ - ω), _, corner_of_side hs hlt hmax.1 hN (h1231 θ ω K hs hlt hmax hN)
      (by rw [hA]; exact hH) hX, ?_⟩
    rw [coe_e2Rot]; exact image_mono hSK
  · push Not at hX
    set K' := mirrorθ θ ω '' K with hK'def
    have hmax' := hmax.image_mirrorθ
    have hN' : nicheθ θ ω K' ⊆ K' := by rw [nicheθ_mirrorθ]; exact image_mono hN
    have hX' : cornerR θ (mirrorθ θ ω '' K') 0 ≤ cornerR θ K' 0 := by
      rw [hK'def, mirrorθ_image_image]; exact hX.le
    have hA' : hammersleyH θ ≤ areaθ θ ω K' := by rw [areaθ_mirrorθ, hA]; exact hH
    refine ⟨(e2Mirror (al θ ω)).trans (e2Rot (θ - ω)), _,
      corner_of_side hs hlt hmax'.1 hN' (h1231 θ ω K' hs hlt hmax' hN') hA' hX', ?_⟩
    rw [AffineIsometryEquiv.coe_trans, coe_e2Rot, coe_e2Mirror, image_comp]
    refine image_mono ?_
    rw [show mirror (al θ ω) = mirrorθ θ ω from rfl, nicheθ_mirrorθ,
      ← image_sdiff (mirrorθ_injective θ ω)]
    exact image_mono hSK

end AngledSofa.Acute
