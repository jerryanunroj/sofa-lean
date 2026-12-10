import SofaProof.Acute.Uniq2Side
import SofaProof.Acute.UniqMain
import SofaProof.Acute.Assembly
import SofaProof.Acute.FiveCapIsCap
import SofaProof.Acute.Thm1041Value
import SofaProof.Acute.Triples

/-!
# Proposition 12.4.1 (equality in the full-turn bound), reduced to the rigidity statements

Let `0 < θ ≤ π/2` and let `K` be a maximizing θ-cap with `N(K) ⊆ K`. The proof of
Proposition 12.4.1 has these steps:

* `areaθ_eq_toReal_of_isMaxCapθ`: `A(K) = µ(θ)` (Lemma 12.2.2(a));
* `IsMaxCapθ.curvBounds`: `K` satisfies the curvature bounds of Theorem 12.3.1 (from Lemma 12.2.3
  and Proposition 12.2.4, the named input `Thm1231Defect`, then Proposition 7.3.2 and
  Theorem 7.4.3). By Corollary 12.3.2 these give (WI), (I1) and (I2);
* for `θ ≤ φ*`: `A₁(θ) = A(K) ≤ Q(K) ≤ A₁(θ)` (Theorem 8.1.2), so `Q(K) = A₁(θ)`, and the
  equality case of Theorem 8.4.5(b) is the named input `OnePhaseRigid`;
* for `θ > φ*`: `|G_θ| = A(K) ≤ Q_θ(x_K) ≤ Q_θ(x_G) = |G_θ|` (Theorems 9.5.4 and 10.4.1), so
  `Q_θ(x_K) = Q_θ(x_G)`; Corollary 9.6.3 (with Theorem 9.6.4) gives `K = K_G + (v, 0)`. This
  is the named input `FivePhaseRigid`;
* `nicheθ_image_add_horiz`: a horizontal translation translates the niche ("In both cases the
  translation moves each supporting hallway and its open wedge by `(v, 0)`"). Hence
  `K ∖ N(K) = (K_G ∖ N(K_G)) + (v, 0) = G_θ + (v, 0)` (`FiveSofa.RA.Setup.fivePhaseSofa_eq`).

The main result is `prop1241_of`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Named inputs -/

/-- **Theorem 8.4.5(b)** (the equality case of the one-phase bound), in sofa form: for
`0 < θ ≤ φ*`, a θ-cap `K` with `N(K) ⊆ K`, (WI) and `Q(K) = A₁(θ)` is a horizontal translate
of `K_θ`; hence (the translation moves the niche, and `K_θ ∖ N(K_θ) = S_θ`, Theorem 8.1.3)
`K ∖ N(K) = S_θ + (v, 0)`. The cap `K_θ` of Proposition 8.4.1 is not realized in the acute
frame in Lean, so the identification with the one-phase sofa is part of this input. -/
def OnePhaseRigid : Prop :=
  ∀ θ (K : Set ℝ²), 0 < θ → θ ≤ φStar → IsCapθ θ θ K → nicheθ θ θ K ⊆ K → WIθ θ θ K →
    Qone θ θ K = A₁ θ → ∃ v : ℝ, K \ nicheθ θ θ K = (· + !₂[v, 0]) '' onePhaseSofa θ

/-- **Corollary 9.6.3** (rigidity of the triple functional), with the concavity of
Theorem 9.6.4, at the five-phase maximizer of Theorem 10.4.1: for `φ* < θ ≤ π/2` and the
five-phase constants, if `K ∈ K^i_θ`, `N(K) ⊆ K`, `(K, B_K, D_K) ∈ L_θ` and
`Q_θ(K, B_K, D_K) = Q_θ(x_G)`, then the caps differ by a horizontal translation. -/
def FivePhaseRigid : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    ∀ K : Set ℝ², InTriples θ φ K (Bcut θ φ K) (Dcut θ φ K) → nicheθ θ θ K ⊆ K →
      Qθ θ φ K (Bcut θ φ K) (Dcut θ φ K) =
        Qθ θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam))
          (Dcut θ φ (fiveCap θ φ ψ lam)) →
      ∃ v : ℝ, K = (· + !₂[v, 0]) '' fiveCap θ φ ψ lam

/-! ## The niche of a horizontal translate -/

theorem inner_horiz_u_pi_div_two (v : ℝ) : ⟪(!₂[v, 0] : ℝ²), u (π / 2)⟫ = 0 := by
  simp [u, cos_pi_div_two, sin_pi_div_two, EuclideanSpace.inner_eq_star_dotProduct,
    Fin.sum_univ_two, dotProduct]

/-- A horizontal translation translates the niche of a full-turn cap: the supporting hallways
and their open wedges move by the same vector, and the fan `Υ = {y ≥ 0}` is invariant. -/
theorem nicheθ_image_add_horiz (hKc : IsCompact K) (hne : K.Nonempty) (v : ℝ) :
    nicheθ θ θ ((· + !₂[v, 0]) '' K) = (· + !₂[v, 0]) '' nicheθ θ θ K := by
  set w : ℝ² := !₂[v, 0]
  have hal : al θ θ = π / 2 := by simp only [al]; ring
  have hw : ⟪w, u (al θ θ)⟫ = 0 := by rw [hal]; exact inner_horiz_u_pi_div_two v
  conv_rhs => rw [Set.image_add_right]
  ext p
  simp only [nicheθ, fanθ, wedgeS, hpLt, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_preimage,
    exists_prop, supportFn_translate hKc hne, inner_add_left, inner_neg_left, hw]
  have h1 : ⟪w, u (π / 2)⟫ = 0 := inner_horiz_u_pi_div_two v
  have hp1 : (p + -w) 1 = p 1 := by simp [w]
  rw [hp1]
  constructor
  · rintro ⟨⟨h0, h0'⟩, t, ht, ha, hb⟩
    exact ⟨⟨h0, by linarith⟩, t, ht, by linarith, by linarith⟩
  · rintro ⟨⟨h0, h0'⟩, t, ht, ha, hb⟩
    exact ⟨⟨h0, by linarith⟩, t, ht, by linarith, by linarith⟩

/-- `K ∖ N(K)` for a horizontal translate. -/
theorem sdiff_nicheθ_image_add_horiz (hKc : IsCompact K) (hne : K.Nonempty) (v : ℝ) :
    (· + !₂[v, 0]) '' K \ nicheθ θ θ ((· + !₂[v, 0]) '' K) =
      (· + !₂[v, 0]) '' (K \ nicheθ θ θ K) := by
  rw [nicheθ_image_add_horiz hKc hne, image_sdiff (add_left_injective _)]

/-! ## The value and the curvature bounds of a maximizer -/

/-- **Lemma 12.2.2(a)** at a full turn: a maximizing θ-cap has `A(K) = µ(θ)`. -/
theorem areaθ_eq_toReal_of_isMaxCapθ (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2)
    (hfin : sofaConstant θ ≠ ⊤) (hK : IsMaxCapθ θ θ K) :
    areaθ θ θ K = (sofaConstant θ).toReal := by
  have hs := setup_self hθ0 hθ1
  refine le_antisymm (areaθ_le_toReal_sofaConstant hs hfin hK.1) ?_
  obtain ⟨B, hB⟩ := thm663a θ θ hs
  obtain ⟨KH, hKH, -, hAH⟩ := lemma561Cap θ hθ0 hθ1
  have hH := two_lt_hammersleyH hθ0 hθ1
  have hA0 : 0 ≤ areaθ θ θ K := by linarith [hK.2 KH hKH]
  have hle := sofaConstantLeArea_of' Obtuse.lem321 lemma561Cap cornerStep θ B hθ0 hθ1 hB
  exact ENNReal.toReal_le_of_le_ofReal hA0 (hle.trans (ENNReal.ofReal_le_ofReal (hK.2 B hB.1)))

/-- **Theorem 12.3.1**, curvature part: a maximizing θ-cap is a defect limit (Lemma 12.2.3 and
Proposition 12.2.4), hence satisfies the curvature bounds (Proposition 7.3.2, Theorem 7.4.3). -/
theorem IsMaxCapθ.curvBounds (h1231d : Thm1231Defect) (h732 : Prop732) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ π / 2) (hK : IsMaxCapθ θ θ K) : CurvBounds θ θ K :=
  (h1231d θ θ K (setup_self hθ0 hθ1) hK).curvBounds (thm743_of h732) (setup_self hθ0 hθ1)

/-! ## Proposition 12.4.1 -/

/-- **Proposition 12.4.1** (equality in the full-turn bound), the `K ∖ N(K)` half, from
Lemma 12.2.3 with Proposition 12.2.4 (`Thm1231Defect`), Proposition 7.3.2, Proposition A.4.3,
Theorems 9.5.4 and 10.4.1, and the rigidity statements Theorem 8.4.5(b) (`OnePhaseRigid`) and
Corollary 9.6.3 (`FivePhaseRigid`). -/
theorem prop1241_of (pa : AcuteParameters) (ab : AcuteBounds) (h1231d : Thm1231Defect)
    (h732 : Prop732) (hA43 : PropA43) (h954 : Thm954) (hmax : Thm1041Max)
    (hval : Thm1041Value) (hone : OnePhaseRigid) (hfive : FivePhaseRigid) : Prop1241 := by
  intro θ K hθ0 hθ1 hK hN
  have hpi := pi_pos
  have hs := setup_self hθ0 hθ1
  obtain ⟨m, hm⟩ := isMovingSofa_G pa ab hθ0 hθ1
  have hvG := sofaConstant_eq_volume_G pa ab hθ0 hθ1
  have hfin : sofaConstant θ ≠ ⊤ := by
    rw [hvG]; exact (hm.isCompact hθ0 (by linarith)).measure_lt_top.ne
  have hA := areaθ_eq_toReal_of_isMaxCapθ hθ0 hθ1 hfin hK
  have hcb := hK.curvBounds h1231d h732 hθ0 hθ1
  rcases le_or_gt θ φStar with hφ | hφ
  · -- the one-phase regime
    have hlt : θ < π / 2 := hφ.trans_lt φStar_lt_pi_div_two'
    have hwi := hcb.wi hθ0 hθ1
    have hAQ := thm812b θ K hθ0 hlt hcb.isCap hwi
    have hQ := thm812a θ K hθ0 hlt hcb.isCap
    obtain ⟨-, -, hμ⟩ := ab.one θ hθ0 hφ
    have hμ' : (sofaConstant θ).toReal = A₁ θ := by
      rw [hμ, ENNReal.toReal_ofReal]
      have h2 := two_lt_hammersleyH hθ0 hθ1
      have := hammersleyH_le_toReal hθ0 hθ1 hfin
      rw [hμ] at this
      by_contra hneg
      push Not at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero] at this
      linarith
    obtain ⟨v, hv⟩ := hone θ K hθ0 hφ hcb.isCap hN hwi (le_antisymm hQ (by linarith))
    exact ⟨v, by rw [hv, G_of_le hφ]⟩
  · -- the five-phase regime
    set φ := (fivePhaseConstants θ).1
    set ψ := (fivePhaseConstants θ).2.1
    set lam := (fivePhaseConstants θ).2.2
    have hsp : FivePhaseSpec θ φ ψ lam := fivePhaseSpec_fivePhaseConstants pa hφ hθ1
    have hφ0 : 0 < φ := hsp.1
    have hφ1 : φ < θ / 2 := hsp.2.1.trans hsp.2.2.1
    have hG : G θ = fivePhaseSofa θ φ ψ lam := G_of_lt hφ
    -- the width condition (Corollary 12.3.2)
    have hwidth : WidthCond θ φ K := by
      by_contra hnot
      have hvol := prop1031a θ φ K hθ0 hθ1 hφ0 hφ1 hcb.isCap hnot
      have e1 := hammersleyH_le_toReal hθ0 hθ1 hfin
      have e2 : areaθ θ θ K ≤ (volume K).toReal := sub_le_self _ ENNReal.toReal_nonneg
      have e3 := hA43 θ hφ hθ1 φ ψ lam hsp
      linarith
    have hinj : IsInjCapθ θ φ K := ⟨hcb.isCap, hcb.injCond hθ0 hθ1, hwidth⟩
    have hT := thm947 θ φ K hθ0 hθ1 hφ0 hφ1 hinj hN
    have hAQ := h954 θ φ K hθ0 hθ1 hφ0 hφ1 hinj hN
    have hQ := hmax θ hφ hθ1 φ ψ lam hsp K _ _ hT
    have hV := hval θ hφ hθ1 φ ψ lam hsp
    have hμ : (sofaConstant θ).toReal = (volume (fivePhaseSofa θ φ ψ lam)).toReal := by
      rw [hvG, hG]
    obtain ⟨v, hv⟩ := hfive θ hφ hθ1 φ ψ lam hsp K hT hN (le_antisymm hQ (by linarith))
    have hKG := isCapθ_fiveCap hφ hθ1 hsp
    have S : FiveSofa.RA.Setup θ φ ψ lam := ⟨hθ0, hθ1, hsp⟩
    refine ⟨v, ?_⟩
    rw [hv, sdiff_nicheθ_image_add_horiz hKG.isCompact hKG.nonempty, hG,
      S.fivePhaseSofa_eq]

end AngledSofa.Acute
