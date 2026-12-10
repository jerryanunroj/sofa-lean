import SofaProof.Paper.Ch12_L1222
import SofaProof.Paper.Ch08_T813Cap
import SofaProof.Paper.Ch12StripOrientation
import SofaProof.Paper.Ch03_L342
import SofaProof.Paper.Ch03_D311
import SofaProof.Paper.Ch11_L1111
import SofaProof.Acute.FiveCapIsCap

/-!
# Proposition 12.4.1 and Theorem 12.5.1, as printed

**Proposition 12.4.1** (Equality in the full-turn bound). Let `K_G` denote the cap of `G_θ`.
If a maximizing θ-cap `K` contains its niche, then for some `v ∈ ℝ`,
`K = K_G + (v, 0)` and `K ∖ N(K) = G_θ + (v, 0)` (`prop1241_full`).

The second equation is `Acute.prop1241_of`, closed here with its proved inputs. The first
follows from it: by Theorem 5.5.5(a), `K = C(K ∖ N(K))`, and the cap of a horizontal translate
is the translate of the cap (`capOf_image_add_horiz`). `K_G` is `capG θ = C(G_θ)`; it is the
five-phase cap of Theorem 10.4.1 for `φ* < θ ≤ π/2` (`capG_of_lt`) and, for `0 < θ ≤ φ*`, the
cap `K_θ` of Proposition 8.4.1 translated by `(tan(θ/2), 0)` (`capG_of_le`). That translation is
only the change between the frame of Proposition 8.4.1 and the frame in which the Lean `S_θ` is
defined.

**Theorem 12.5.1** (Uniqueness of the optimal sofa, `0 < θ ≤ π/2`). Every optimal sofa is
congruent to `G_θ`, and each of its motions has net rotation `ω ≥ θ` with `θ − ω ∈ πℤ`
(`thm1251_full`). The congruence is `equalityCasesAcute_of`. The net rotation uses Lemma 11.1.1
(`ω > 0`), Theorem 12.4.4(a) (the widths of `G_θ`) and Lemma 3.4.2 (`θ − ω ∈ πℤ`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory
open AngledSofa.Acute
open scoped RealInnerProductSpace unitInterval

variable {θ : ℝ}

/-- A horizontal translation translates the full-turn cap `C(S)`. -/
theorem capOf_image_add_horiz {S : Set ℝ²} (hSc : IsCompact S) (hne : S.Nonempty) (v : ℝ) :
    capOf θ θ ((· + !₂[v, 0]) '' S) = (· + !₂[v, 0]) '' capOf θ θ S := by
  set w : ℝ² := !₂[v, 0]
  have hal : al θ θ = π / 2 := by simp only [al]; ring
  have h1 : ⟪w, u (π / 2)⟫ = 0 := inner_horiz_u_pi_div_two v
  have hp1 : ∀ p : ℝ², (p + -w) 1 = p 1 := fun p => by simp [w]
  conv_rhs => rw [Set.image_add_right]
  ext p
  simp only [capOf, Pθ, Hstrip, QplusSθ, hpLe, mem_inter_iff, mem_iInter, mem_ofPred_eq,
    mem_preimage, supportFn_translate hSc hne, inner_add_left, inner_neg_left, hal, h1, hp1]
  constructor
  · rintro ⟨⟨⟨h0, h0'⟩, h2, h3⟩, h⟩
    exact ⟨⟨⟨h0, h0'⟩, by linarith, by linarith⟩, fun t ht => ⟨by linarith [(h t ht).1],
      by linarith [(h t ht).2]⟩⟩
  · rintro ⟨⟨⟨h0, h0'⟩, h2, h3⟩, h⟩
    exact ⟨⟨⟨h0, h0'⟩, by linarith, by linarith⟩, fun t ht => ⟨by linarith [(h t ht).1],
      by linarith [(h t ht).2]⟩⟩


/-- `G_θ` is compact and nonempty. -/
theorem isCompact_G (h0 : 0 < θ) (h1 : θ ≤ π / 2) : IsCompact (G θ) ∧ (G θ).Nonempty := by
  obtain ⟨m, hm⟩ := isMovingSofa_G acuteParameters
    (acuteBounds_of acuteParameters acuteBoundsBelow) h0 h1
  exact ⟨hm.isCompact h0 (by linarith [pi_pos]), hm.isConnected.nonempty⟩

/-- `K_G`, the cap of `G_θ` (Section 12.4): `K_G = C(G_θ)` at a full turn. -/
def capG (θ : ℝ) : Set ℝ² := capOf θ θ (G θ)

/-- In the one-phase range `0 < θ ≤ φ*`, `K_G` is the cap `K_θ` of Proposition 8.4.1
(`cap841K θ θ`), up to the translation by `(τ, 0)`, `τ = tan(θ/2)`, between the frame of
Proposition 8.4.1 and the frame of the one-phase sofa `S_θ` (`t813cap_onePhaseSofa_eq`). -/
theorem capG_of_le (h0 : 0 < θ) (hφ : θ ≤ φStar) :
    capG θ = (· + !₂[tan (θ / 2), 0]) '' cap841K θ θ := by
  have h1 : θ ≤ π / 2 := hφ.trans φStar_lt_pi_div_two'.le
  obtain ⟨hcap, hN, -, heq, -, -⟩ := t813cap_first h0 hφ
  obtain ⟨hstd, hK, -, -⟩ := thm555a θ θ _ (setup_self h0 h1) hcap hN
  rw [capG, G_of_le hφ, heq, capOf_image_add_horiz hstd.isCompact hstd.isConnected.nonempty, hK]

/-- In the five-phase range `φ* < θ ≤ π/2`, `K_G` is the matched five-phase cap of
Theorem 10.4.1 at the five-phase constants. -/
theorem capG_of_lt (hφ : φStar < θ) (h1 : θ ≤ π / 2) :
    capG θ = fiveCap θ (fivePhaseConstants θ).1 (fivePhaseConstants θ).2.1
      (fivePhaseConstants θ).2.2 := by
  have hsp := fivePhaseSpec_fivePhaseConstants acuteParameters hφ h1
  have S : FiveSofa.RA.Setup θ _ _ _ := ⟨φStar_pos'.trans hφ, h1, hsp⟩
  rw [capG, G_of_lt hφ, S.fivePhaseSofa_eq, (thm555a θ θ _ (setup_self S.1 h1)
    (isCapθ_fiveCap hφ h1 hsp) (fiveCap_niche_subset hφ h1 hsp)).2.1]

/-- **Proposition 12.4.1** (Equality in the full-turn bound), as printed. Let `0 < θ ≤ π/2`. If
a maximizing θ-cap `K` contains its niche, then for some `v ∈ ℝ`,
`K = K_G + (v, 0)` and `K ∖ N(K) = G_θ + (v, 0)`, where `K_G = C(G_θ)` is the cap of `G_θ`
(`capG`; it is identified with `K_θ` and with the five-phase cap in `capG_of_le`,
`capG_of_lt`). -/
theorem prop1241_full (h0 : 0 < θ) (h1 : θ ≤ π / 2) {K : Set ℝ²} (hK : IsMaxCapθ θ θ K)
    (hN : nicheθ θ θ K ⊆ K) :
    ∃ v : ℝ, K = (· + !₂[v, 0]) '' capG θ ∧ K \ nicheθ θ θ K = (· + !₂[v, 0]) '' G θ := by
  have h1241 : Prop1241 :=
    Acute.prop1241_of acuteParameters (acuteBounds_of acuteParameters acuteBoundsBelow)
      Acute.thm1231Defect acuteBoundsBelow.prop732
      (Acute.propA43_of acuteParameters.fiveUnique Acute.phaseCubicBound)
      acuteBoundsBelow.thm954 acuteBoundsBelow.thm1041Max
      (Acute.thm1041Value_of Acute.fiveQValue) Acute.onePhaseRigid
      (Acute.fivePhaseRigid_of equalityAcuteInputs.thm962Rigid)
  obtain ⟨v, hv⟩ := h1241 θ K h0 h1 hK hN
  refine ⟨v, ?_, hv⟩
  obtain ⟨-, hcap, -, -⟩ := thm555a θ θ K (setup_self h0 h1) hK.1 hN
  obtain ⟨hGc, hGne⟩ := isCompact_G h0 h1
  rw [← hcap, hv, capOf_image_add_horiz hGc hGne, capG]

/-- **Theorem 12.5.1** (Uniqueness of the optimal sofa, `0 < θ ≤ π/2`), as printed. Let
`0 < θ ≤ π/2`. A moving sofa has area `µ(θ)` if and only if it is congruent to `G_θ` (so every
optimal sofa is congruent to `G_θ`), and each motion of an optimal sofa has net rotation
`ω ≥ θ` with `θ − ω ∈ πℤ`. -/
theorem thm1251_full (h0 : 0 < θ) (h1 : θ ≤ π / 2) :
    (∀ s : Set ℝ², (∃ m, IsMovingSofa θ s m) →
      (volume s = sofaConstant θ ↔ ∃ g : E(2), s = g '' G θ)) ∧
    (∀ (s : Set ℝ²) (m : I → E(2)) (ω : ℝ), volume s = sofaConstant θ →
      Obtuse.PatternI.HasNetRotation θ s m ω → θ ≤ ω ∧ ∃ n : ℤ, θ - ω = n * π) := by
  have hE := equalityCasesAcute_of acuteBoundsBelow equalityAcuteInputs θ h0 h1
  refine ⟨hE, ?_⟩
  intro s m ω hvol hrot
  have hpi := pi_pos
  have hθπ : θ < π := by linarith
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hθπ
  obtain ⟨g, rfl⟩ := (hE s ⟨m, hrot.1⟩).1 hvol
  -- `ω > 0` (Lemma 11.1.1)
  obtain ⟨hm, ϑ, hϑc, hϑ0, hϑ, hω⟩ := hrot
  have hA : ENNReal.ofReal (hammersleyH θ) ≤ volume (g '' G θ) :=
    hvol ▸ lemma561_of lemma561Cap θ h0 h1
  have hωpos : 0 < ω := hω ▸ (lemma1111 h0 h1 hm hA hϑc hϑ0 hϑ).1
  -- `θ − ω ∈ πℤ` (Theorem 12.4.4(a) and Lemma 3.4.2)
  have heq : (· + (0 : ℝ²)) '' (rot 0 '' (g '' G θ)) = g '' G θ := by
    simp [rot_zero]
  have hrot' : Obtuse.PatternI.HasNetRotation θ ((· + (0 : ℝ²)) '' (rot 0 '' (g '' G θ))) m ω := by
    rw [heq]; exact ⟨hm, ϑ, hϑc, hϑ0, hϑ, hω⟩
  obtain ⟨ϑ', b, hmot, hϑ', -, -⟩ := motion_of_movingSofa hsθ hrot'
  obtain ⟨n, hn⟩ := lem342_motion h0 hθπ (isCompact_G h0 h1).1 (thm1244a h0 h1).2 g hmot
  rw [hϑ'] at hn
  refine ⟨?_, n, hn⟩
  -- `ω > 0` and `θ ≤ π/2` force `n ≤ 0`
  have hlt : (n : ℝ) * π < 1 * π := by linarith
  have hn1 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right hlt hpi.le
  have hn1' : n < 1 := by exact_mod_cast hn1
  have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast (show n ≤ 0 by omega)
  nlinarith

end AngledSofa.Paper
