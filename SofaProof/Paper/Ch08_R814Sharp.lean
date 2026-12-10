import SofaProof.Paper.Ch12_C1232
import SofaProof.Paper.Ch08_T813Cap
import SofaProof.Acute.Eq12One

/-!
# Remark 8.1.4, last sentence: the bound of Theorem 8.1.2 is not sharp for `θ > φ*`

Remark 8.1.4 ends: "For `θ > φ*` the bound of Theorem 8.1.2 is still valid but not sharp,
exactly as `1 + π²/8` exceeds Gerver's constant." Theorem 8.1.2 bounds the area of every
monotone sofa rotating by `θ ∈ (0, π/2)` whose cap satisfies (WI) by `A₁(θ)`. This file proves
the strongest form of "not sharp": for `φ* < θ < π/2` the sofa constant itself is strictly
below the bound,

  `µ(θ) < A₁(θ)`   (`remark814_not_sharp`).

So no moving sofa has area `A₁(θ)` (`remark814_volume_lt`), in particular none of the sofas to
which Theorem 8.1.2 applies, and the supremum of their areas, being at most `µ(θ)`, is also
`< A₁(θ)`. For caps the same holds: every θ-cap has `A(K) < A₁(θ)` (`remark814_areaθ_lt`).

The range `φ* < θ < π/2` is the range of the remark: at `θ = π/2` the bound `A₁` is not
defined (Remark 8.1.4 treats it as the limit `1 + π²/8`, `Ch08_R814.lean`).

## Proof

* (Equality case of Theorem 8.1.2(a) for every acute angle.) Theorem 8.4.5(b)
  (`Acute.onePhaseRigid`) is stated in the repository for `0 < θ ≤ φ*`, but its proof uses only
  `θ < π/2`: a θ-cap with `Q(K) = A₁(θ)` satisfies `K ∖ N(K) = S_θ + (v, 0)`, where
  `S_θ = onePhaseSofa θ = K_θ ∖ N(K_θ)` (`thm813_onePhaseSofa_eq`). This is
  `onePhaseRigid_acute`, for every `0 < θ < π/2`.
* For `φ* < θ < π/2` the area of `S_θ = K_θ ∖ N(K_θ)` is `A(K_θ) < A₁(θ)` (Theorem 8.1.3,
  `thm813_second`): `volume_onePhaseSofa_lt`.
* By the Main Theorem (`acuteBounds_of acuteParameters acuteBoundsBelow`), `µ(θ) = |G_θ|` for
  the five-phase sofa `G_θ = K ∖ N(K)`, `K` the five-phase cap (`fivePhaseSofa_eq`), with
  `A(K) = |G_θ|` (`areaθ_fiveCap`). Every θ-cap has `A ≤ µ(θ)` (Lemma 12.2.2(a)), so `K` is a
  maximizing θ-cap, and it satisfies (WI) by Corollary 12.3.2 (`cor1232_wi_inj`).
* Theorem 8.1.2: `|G_θ| = A(K) ≤ Q(K) ≤ A₁(θ)`. If `|G_θ| = A₁(θ)`, then `Q(K) = A₁(θ)`, so
  `K ∖ N(K)` is a translate of `S_θ`, of area `< A₁(θ)`: a contradiction.
-/

noncomputable section

namespace AngledSofa.Paper.R814Sharp

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-- **Theorem 8.4.5(b) for every acute angle** (sofa form): for `0 < θ < π/2`, a θ-cap `K` with
`Q(K) = A₁(θ)` satisfies `K ∖ N(K) = S_θ + (v, 0)` for some `v`. The proof is that of
`Acute.onePhaseRigid` (stated there for `θ ≤ φ*`, which it uses only through `θ < π/2`). -/
theorem onePhaseRigid_acute {θ : ℝ} {K : Set ℝ²} (h0 : 0 < θ) (h1 : θ < π / 2)
    (hK : IsCapθ θ θ K) (hQ : Qone θ θ K = A₁ θ) :
    ∃ v : ℝ, K \ nicheθ θ θ K = (· + !₂[v, 0]) '' onePhaseSofa θ := by
  have hs : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])).ne'
  have hc : cos θ ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩).ne'
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  have ha1 : suppA θ K θ = 1 := hK.supp_end
  have hb1 : suppB K 0 = 1 := by simp only [suppB, be_zero]; exact hK.supp_top
  rw [Qone_eq_Phi h0 h1 hK] at hQ
  have hsq := Fn.squares_ae_zero h0 h1 hLa hLb ha1 hb1 hQ
  set C := Fn.yD θ (suppB K) θ / sin θ
  have hy := Fn.yD_eq_of_mL h0 h1 hLb hb1 (hsq.mono fun t ht ht' => (ht ht').2)
  have hx := Fn.xD_eq_of_fL h0 h1 hLa ha1 C hy (hsq.mono fun t ht ht' => (ht ht').1)
  set v := -(C + tan (θ / 2)) with hv
  have hav : ∀ t ∈ Icc 0 θ, ∀ p : ℝ²,
      OnePhase.aval θ t (p 0 - v) (p 1) = ⟪p, u (al θ t)⟫ - suppA θ K t := by
    intro t ht p
    have e := hx t ht
    have e2 := OnePhase.Y_inner_u_al hs hc t
    simp only [Fn.xD] at e
    rw [inner_u_al]
    simp only [OnePhase.aval]
    linarith
  have hbv : ∀ t ∈ Icc 0 θ, ∀ p : ℝ²,
      OnePhase.bval θ t (p 0 - v) (p 1) = ⟪p, u (be t)⟫ - suppB K t := by
    intro t ht p
    have e : suppB K t - 1 - Fn.Bs θ t = C * sin t := hy t ht
    have e2 := OnePhase.Y_inner_u_be hs hc t
    rw [inner_u_be]
    simp only [OnePhase.bval]
    linear_combination e - e2 + sin t * hv
  refine ⟨v, ?_⟩
  ext p
  rw [Set.image_add_right, mem_preimage, OnePhase.mem_onePhaseSofa_iff h0 hs hc]
  have e0 : (p + -!₂[v, 0]) 0 = p 0 - v := by simp; ring
  have e1 : (p + -!₂[v, 0]) 1 = p 1 := by simp
  rw [e0, e1, Set.mem_sdiff, hK.mem_iff_full]
  have hal : ∀ q : ℝ², ⟪q, u (al θ θ)⟫ = q 1 := fun q => by
    rw [inner_u_al, sub_self, sin_zero, cos_zero]; ring
  have hbe : ∀ q : ℝ², ⟪q, u (be 0)⟫ = q 1 := inner_u_be_zero
  simp only [nicheθ, fanθ, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop, wedgeS, hpLt,
    OnePhase.InCap, OnePhase.InWedge, hal]
  constructor
  · rintro ⟨⟨hp0, hK'⟩, hN⟩
    refine ⟨⟨hp0, ?_, fun t ht => ⟨?_, ?_⟩⟩, fun t ht hw => ?_⟩
    · have := (hK' θ ⟨h0.le, le_rfl⟩).1
      rw [hal, ha1] at this; exact this
    · rw [hav t ht]; linarith [(hK' t ht).1]
    · rw [hbv t ht]; linarith [(hK' t ht).2]
    · rw [hav t ht, hbv t ht] at hw
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        have := hw.2
        rw [hbe, hb1] at this; linarith
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · subst h'
        have := hw.1
        rw [hal, ha1] at this; linarith
      simp only [suppA, suppB] at hw
      exact hN ⟨⟨hp0, hp0⟩, t, ⟨h, h'⟩, by linarith [hw.1], by linarith [hw.2]⟩
  · rintro ⟨⟨hp0, -, hcap⟩, hw⟩
    refine ⟨⟨hp0, fun t ht => ⟨?_, ?_⟩⟩, ?_⟩
    · have := (hcap t ht).1; rw [hav t ht] at this; linarith
    · have := (hcap t ht).2; rw [hbv t ht] at this; linarith
    · rintro ⟨-, t, ht, hA, hB⟩
      refine hw t (Ioo_subset_Icc_self ht) ⟨?_, ?_⟩
      · rw [hav t (Ioo_subset_Icc_self ht)]; simp only [suppA]; linarith
      · rw [hbv t (Ioo_subset_Icc_self ht)]; simp only [suppB]; linarith

/-- For `φ* < θ < π/2` the set `S_θ = K_θ ∖ N(K_θ)` has area `A(K_θ) < A₁(θ)`
(Theorem 8.1.3, second sentence). -/
theorem volume_onePhaseSofa_lt {θ : ℝ} (hφ : φStar < θ) (h1 : θ < π / 2) :
    (volume (onePhaseSofa θ)).toReal < A₁ θ := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  obtain ⟨hsub, hlt⟩ := thm813_second hφ h1
  have hcap : volume (OnePhase.cap θ) ≠ ⊤ := by
    rw [OnePhase.volume_cap h0 h1]; exact ENNReal.ofReal_ne_top
  have hN : volume (nicheθ θ θ (OnePhase.cap θ)) ≠ ⊤ := ne_top_of_le_ne_top hcap (measure_mono hsub)
  rw [thm813_onePhaseSofa_eq h0 h1,
    measure_sdiff hsub (thm813_measurableSet_niche θ).nullMeasurableSet hN,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hcap]
  exact hlt

/-- The five-phase cap at `φ* < θ < π/2` (with the constants of the Main Theorem) is a
maximizing θ-cap with `A(K) = µ(θ) = |G_θ|`. -/
theorem fiveCap_facts {θ : ℝ} (hφ : φStar < θ) (h1 : θ < π / 2) :
    ∃ φ ψ lam, IsMaxCapθ θ θ (fiveCap θ φ ψ lam) ∧
      sofaConstant θ = volume (fivePhaseSofa θ φ ψ lam) ∧ sofaConstant θ ≠ ⊤ ∧
      areaθ θ θ (fiveCap θ φ ψ lam) = (sofaConstant θ).toReal ∧
      fivePhaseSofa θ φ ψ lam = fiveCap θ φ ψ lam \ nicheθ θ θ (fiveCap θ φ ψ lam) := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  have ab := acuteBounds_of acuteParameters acuteBoundsBelow
  obtain ⟨φ, ψ, lam, hsp, ⟨m, hm⟩, hv⟩ := ab.five θ hφ h1.le
  have hfin : sofaConstant θ ≠ ⊤ := by
    rw [hv]; exact (hm.isCompact h0 (by linarith [pi_pos])).measure_lt_top.ne
  have hA : areaθ θ θ (fiveCap θ φ ψ lam) = (sofaConstant θ).toReal := by
    rw [areaθ_fiveCap hφ h1.le hsp, hv]
  refine ⟨φ, ψ, lam, ⟨isCapθ_fiveCap hφ h1.le hsp, fun K' hK' => ?_⟩, hv, hfin, hA,
    (⟨h0, h1.le, hsp⟩ : FiveSofa.RA.Setup θ φ ψ lam).fivePhaseSofa_eq⟩
  rw [hA]
  exact areaθ_le_toReal_sofaConstant (setup_self h0 h1.le) hfin hK'

/-- **Remark 8.1.4, last sentence** ("for `θ > φ*` the bound of Theorem 8.1.2 is still valid but
not sharp"), real form: for `φ* < θ < π/2`, `µ(θ)` is finite and `µ(θ) < A₁(θ)`. -/
theorem remark814_not_sharp_toReal {θ : ℝ} (hφ : φStar < θ) (h1 : θ < π / 2) :
    sofaConstant θ ≠ ⊤ ∧ (sofaConstant θ).toReal < A₁ θ := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  obtain ⟨φ, ψ, lam, hmax, hv, hfin, hA, hG⟩ := fiveCap_facts hφ h1
  set K := fiveCap θ φ ψ lam
  have hWI := (cor1232_wi_inj h0 h1.le hmax).1
  have hb := thm812b θ K h0 h1 hmax.1 hWI
  have ha := thm812a θ K h0 h1 hmax.1
  refine ⟨hfin, ?_⟩
  rw [← hA]
  refine lt_of_le_of_ne (hb.trans ha) fun heq => ?_
  have hQ : Qone θ θ K = A₁ θ := le_antisymm ha (heq ▸ hb)
  obtain ⟨v, hv'⟩ := onePhaseRigid_acute h0 h1 hmax.1 hQ
  have hvol : (volume (K \ nicheθ θ θ K)).toReal = A₁ θ := by
    rw [← hG, ← hv, ← hA, heq]
  rw [hv', AngledSofa.Paper.t813cap_volume_translate] at hvol
  linarith [volume_onePhaseSofa_lt hφ h1]

/-- **Remark 8.1.4, last sentence**: for `φ* < θ < π/2`, `µ(θ) < A₁(θ)`. The bound `A₁(θ)` of
Theorem 8.1.2 is therefore not sharp: it is not even approached by moving sofas. -/
theorem remark814_not_sharp {θ : ℝ} (hφ : φStar < θ) (h1 : θ < π / 2) :
    sofaConstant θ < ENNReal.ofReal (A₁ θ) := by
  obtain ⟨hfin, hlt⟩ := remark814_not_sharp_toReal hφ h1
  rwa [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]

/-- No moving sofa rotating by `θ ∈ (φ*, π/2)` has area `A₁(θ)`; in fact the areas are bounded
by `µ(θ) < A₁(θ)`. -/
theorem remark814_volume_lt {θ : ℝ} (hφ : φStar < θ) (h1 : θ < π / 2) {S : Set ℝ²}
    (hS : ∃ m, IsMovingSofa θ S m) : volume S < ENNReal.ofReal (A₁ θ) :=
  lt_of_le_of_lt (le_iSup₂ (f := fun (s : Set ℝ²) (_ : ∃ m, IsMovingSofa θ s m) => volume s) S hS)
    (remark814_not_sharp hφ h1)

/-- Cap form: for `φ* < θ < π/2` every θ-cap has `A(K) < A₁(θ)` (in particular every θ-cap with
(WI), to which Theorem 8.1.2 applies). -/
theorem remark814_areaθ_lt {θ : ℝ} (hφ : φStar < θ) (h1 : θ < π / 2) {K : Set ℝ²}
    (hK : IsCapθ θ θ K) : areaθ θ θ K < A₁ θ := by
  have h0 : 0 < θ := φStar_pos'.trans hφ
  obtain ⟨hfin, hlt⟩ := remark814_not_sharp_toReal hφ h1
  exact (areaθ_le_toReal_sofaConstant (setup_self h0 h1.le) hfin hK).trans_lt hlt

end AngledSofa.Paper.R814Sharp
