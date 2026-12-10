import SofaProof.Acute.Conc96Cap

/-!
# Theorem 9.6.4 and Proposition 9.6.5: `Q_θ` along Minkowski segments

Along a Minkowski segment `P_λ = (K_λ, B_λ, D_λ)` between two triples, `λ ↦ Q_θ(P_λ)` is a
quadratic polynomial (Proposition 9.6.1, via Lemma 9.1.2):

  `Q_θ(P_λ) = (1−λ)² Q_θ(P) + λ(1−λ) M(P, P*) + λ² Q_θ(P*)`   (`Qθ_mix_expand`),

with the symmetric mixed form `M = Qmix`. Its second derivative is `−2(M − Q_θ(P) − Q_θ(P*))`.

* **Theorem 9.6.2** (the sum of squares) says that `−d²Q_θ/dλ² ≥ 0` on `L_θ`. Its consequence
  `Q_θ(P) + Q_θ(P*) ≤ M(P, P*)` is the named statement `Thm962Nonneg` (not proved here).
* **Theorem 9.6.4** (`Thm964Concave`): `Q_θ` is concave along segments of `L_θ`. It follows
  from `Thm962Nonneg` and the expansion (`thm964Concave_of_thm962Nonneg`).
* **Proposition 9.6.5** (`Qmix_sub_two_mul_Qθ`): if `X_B = q^R` and `Y_D = q^L`, the linear
  coefficient `M − 2Q_θ(P)` (the right derivative at `λ = 0`) is `firstVarθ`. This is proved
  here in full: the cap term by Lemma 9.3.2 for the full turn together with the concentration
  of `σ_K` on `J` and the floor, the tails by the arc form of Lemma 9.3.2 (sofa-formal's
  `convB_add_convB_sub`) with the floor ends, the core by Lemma 9.3.3 and (9.2), and the
  endpoint terms cancel at the joins.
* `thm964Prop965_of_thm964Concave : Thm964Concave → Thm964Prop965`, by concavity at `λ = 1/2`
  (the "conversely" half of Lemma 9.1.1). This mirrors sofa-formal's `Qfun_le_add_dirQ`
  (Baek's Theorem 8.5.6).
-/

noncomputable section

namespace AngledSofa.Acute.Conc96

open Real Set Sofa MeasureTheory Filter
open scoped RealInnerProductSpace Interval

variable {θ φ : ℝ} {K B D K' B' D' : Set ℝ²}

/-! ## Elementary identities -/

theorem arcJ_eq_convJ (B : Set ℝ²) (a b : ℝ) : arcJ B a b = Sofa.convJ B a b := by
  unfold arcJ Sofa.convJ; ring

theorem sofa_segJ_eq (p q : ℝ²) : Sofa.segJ p q = Acute.segJ p q := by
  unfold Sofa.segJ Acute.segJ Sofa.cross Acute.cross; ring

theorem segJ_self' (p : ℝ²) : Acute.segJ p p = 0 := by
  unfold Acute.segJ; rw [cross_self, mul_zero]

theorem segJ_comm' (p q : ℝ²) : Acute.segJ p q = -Acute.segJ q p := by
  unfold Acute.segJ; rw [cross_comm]; ring

/-- `J` of a segment with affinely varying endpoints (Theorem 8.5.3 in Baek's numbering for the
right-angle case). -/
theorem segJ_mix_expand' (p p' q q' : ℝ²) (l : ℝ) :
    Acute.segJ ((1 - l) • p + l • p') ((1 - l) • q + l • q') =
      (1 - l) ^ 2 * Acute.segJ p q + l * (1 - l) * (Acute.segJ p q' + Acute.segJ p' q) +
        l ^ 2 * Acute.segJ p' q' := by
  unfold Acute.segJ
  simp only [cross_add_left, cross_add_right, cross_smul_left, cross_smul_right]
  ring

/-! ## The mixed form and the quadratic expansion (Proposition 9.6.1) -/

/-- The symmetric mixed form `M(P, P*)` of `Q_θ`: `Q_θ(P_λ)` has coefficient `λ(1−λ)` on it. -/
def Qmix (θ φ : ℝ) (K B D K' B' D' : Set ℝ²) : ℝ :=
  volB K K' +
    (Sofa.convB (3 * π / 2) (be (θ - φ) + π) D D' + Sofa.convB (3 * π / 2) (be (θ - φ) + π) D' D) +
    (Acute.segJ (vtxM D (be (θ - φ) + π)) (innerC θ K' (θ - φ)) +
      Acute.segJ (vtxM D' (be (θ - φ) + π)) (innerC θ K (θ - φ))) -
    cornB θ K K' φ (θ - φ) +
    (Acute.segJ (innerC θ K φ) (vtxP B' (al θ φ + π)) +
      Acute.segJ (innerC θ K' φ) (vtxP B (al θ φ + π))) +
    (Sofa.convB (al θ φ + π) (3 * π / 2) B B' + Sofa.convB (al θ φ + π) (3 * π / 2) B' B)

/-- **Proposition 9.6.1 (quadraticity)**: `Q_θ` is a quadratic polynomial along Minkowski
segments, `Q_θ(P_λ) = (1−λ)² Q_θ(P) + λ(1−λ) M(P, P*) + λ² Q_θ(P*)`. -/
theorem Qθ_mix_expand (hθ : 0 < sin θ) (hK : IsConvexBody K) (hK' : IsConvexBody K')
    (hB : IsConvexBody B) (hB' : IsConvexBody B') (hD : IsConvexBody D) (hD' : IsConvexBody D')
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Qθ θ φ (mix l K K') (mix l B B') (mix l D D') =
      (1 - l) ^ 2 * Qθ θ φ K B D + l * (1 - l) * Qmix θ φ K B D K' B' D' +
        l ^ 2 * Qθ θ φ K' B' D' := by
  have e1 := volumeReal_mix_expand hK.isCompact hK.convex hK.nonempty hK'.isCompact hK'.convex
    hK'.nonempty hl0 hl1
  simp only [measureReal_def] at e1
  have e2 := convJ_mix_expand hD.isCompact hD.nonempty hD'.isCompact hD'.nonempty hl0 hl1
    (3 * π / 2) (be (θ - φ) + π)
  have e3 := segJ_mix_expand' (vtxM D (be (θ - φ) + π)) (vtxM D' (be (θ - φ) + π))
    (innerC θ K (θ - φ)) (innerC θ K' (θ - φ)) l
  rw [← vtxM_mix hD.isCompact hD.nonempty hD'.isCompact hD'.nonempty hl0 hl1,
    ← innerC_mix hK.isCompact hK.nonempty hK'.isCompact hK'.nonempty hl0 hl1] at e3
  have e4 := curveJ_innerC_mix_expand hθ hK.isCompact hK.nonempty hK'.isCompact hK'.nonempty
    hl0 hl1 φ (θ - φ)
  have e5 := segJ_mix_expand' (innerC θ K φ) (innerC θ K' φ) (vtxP B (al θ φ + π))
    (vtxP B' (al θ φ + π)) l
  rw [← vtxP_mix hB.isCompact hB.nonempty hB'.isCompact hB'.nonempty hl0 hl1,
    ← innerC_mix hK.isCompact hK.nonempty hK'.isCompact hK'.nonempty hl0 hl1] at e5
  have e6 := convJ_mix_expand hB.isCompact hB.nonempty hB'.isCompact hB'.nonempty hl0 hl1
    (al θ φ + π) (3 * π / 2)
  unfold Qθ Qmix
  simp only [arcJ_eq_convJ]
  rw [e1, e2, e3, e4, e5, e6]
  ring

/-! ## The linear coefficient (Proposition 9.6.5) -/

/-- The floor ends of the tails: `h_B(3π/2) = h_D(3π/2) = 0` (from the wall equalities at
`t = θ` and `t = 0`). -/
theorem triples_B_floor (hP : InTriples θ φ K B D) :
    supportFn B (3 * π / 2) = 0 := by
  have h := hP.wallB_right
  rw [al_self, hP.injCap.isCap.supp_top, show π / 2 + π = 3 * π / 2 by ring] at h
  linarith

theorem triples_D_floor (hP : InTriples θ φ K B D) :
    supportFn D (3 * π / 2) = 0 := by
  have h := hP.wallD_left
  rw [be_zero, hP.injCap.isCap.supp_top, show π / 2 + π = 3 * π / 2 by ring] at h
  linarith

/-- **Proposition 9.6.5**: at a triple with `X_B = q^R` and `Y_D = q^L`, the linear coefficient
of `λ ↦ Q_θ(P_λ)` toward `P*` is the first variation `firstVarθ`. -/
theorem Qmix_sub_two_mul_Qθ (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriples θ φ K B D) (hXB : vtxP B (al θ φ + π) = innerC θ K φ)
    (hYD : vtxM D (be (θ - φ) + π) = innerC θ K (θ - φ)) (hP' : InTriples θ φ K' B' D') :
    Qmix θ φ K B D K' B' D' - 2 * Qθ θ φ K B D = firstVarθ θ φ K B D K' B' D' := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hc : 0 < 1 + cos θ := by
    have := cos_nonneg_of_mem_Icc ⟨by linarith, hθ1⟩; linarith
  have hKcap := hP.injCap.isCap
  have hK'cap := hP'.injCap.isCap
  have hKc := hKcap.isCompact
  have hKne := hKcap.nonempty
  have hK'c := hK'cap.isCompact
  have hK'ne := hK'cap.nonempty
  have hBc := hP.body_B.isCompact
  have hBne := hP.body_B.nonempty
  have hB'c := hP'.body_B.isCompact
  have hB'ne := hP'.body_B.nonempty
  have hDc := hP.body_D.isCompact
  have hDne := hP.body_D.nonempty
  have hD'c := hP'.body_D.isCompact
  have hD'ne := hP'.body_D.nonempty
  -- the cap
  have c1 := volB_sub_two_mul_volumeReal hKc hKcap.convex hKne hK'c hK'ne
  rw [setIntegral_cap_eq hθ0 hθ1 hKcap (f := fun ψ => supportFn K' ψ - supportFn K ψ)
    (by simp only [hKcap.supp_floor, hK'cap.supp_floor, sub_zero])] at c1
  simp only [measureReal_def] at c1
  -- the tail `D`
  have hDab : 3 * π / 2 < be (θ - φ) + π := by simp only [be]; linarith
  have c2 := convB_add_convB_sub hDc hDne hD'c hD'ne hDab
  have z2 : Sofa.segJ (vtxP D (3 * π / 2)) (vtxP D' (3 * π / 2)) = 0 :=
    segJ_eq_zero_of_line_zero (by rw [inner_vtxP_u, triples_D_floor hP])
      (by rw [inner_vtxP_u, triples_D_floor hP'])
  have iD : ∫ ψ in Ioo (3 * π / 2) (be (θ - φ) + π), (supportFn D' ψ - supportFn D ψ)
      ∂(sigmaK D) = ∫ t, (supportFn D' (be t + π) - supportFn D (be t + π)) ∂(brSigD θ φ D) := by
    rw [BalCrit.brSigD_eq, BalCrit.integral_map_sub_restrict]
    have e : ∀ ψ : ℝ, be (ψ - (π + π / 2)) + π = ψ := fun ψ => by simp only [be]; ring
    simp only [e]
    congr 2; simp only [be]; ring_nf
  -- the tail `B`
  have hBab : al θ φ + π < 3 * π / 2 := by simp only [al]; linarith
  have c6 := convB_add_convB_sub hBc hBne hB'c hB'ne hBab
  have z6 : Sofa.segJ (vtxM B (3 * π / 2)) (vtxM B' (3 * π / 2)) = 0 :=
    segJ_eq_zero_of_line_zero (by rw [inner_vtxM_u, triples_B_floor hP])
      (by rw [inner_vtxM_u, triples_B_floor hP'])
  have iB : ∫ ψ in Ioo (al θ φ + π) (3 * π / 2), (supportFn B' ψ - supportFn B ψ)
      ∂(sigmaK B) = ∫ t, (supportFn B' (al θ t + π) - supportFn B (al θ t + π)) ∂(brSigB θ φ B) := by
    rw [BalCrit.brSigB_eq, BalCrit.integral_map_sub_restrict]
    have e : ∀ ψ : ℝ, al θ (ψ - (π + (π / 2 - θ))) + π = ψ := fun ψ => by simp only [al]; ring
    simp only [e]
    congr 2; simp only [al]; ring_nf
  -- the core
  have hpq : φ ≤ θ - φ := by linarith
  have c4 := cornB_sub_two_mul_curveJ hs hKc hKne hK'c hK'ne hpq
  have iC : ∫ t in φ..(θ - φ), Acute.cross (innerC θ K' t - innerC θ K t) (innerD θ K t) =
      ∫ t in φ..(θ - φ), (capArmG θ K t * (supportFn K' (al θ t) - supportFn K (al θ t)) +
        capArmF θ K t * (supportFn K' (be t) - supportFn K (be t))) :=
    intervalIntegral.integral_congr fun t _ => cross_sub_innerD hs hc t
  rw [iC] at c4
  rw [iD, sofa_segJ_eq, sofa_segJ_eq] at c2
  rw [iB, sofa_segJ_eq, sofa_segJ_eq] at c6
  rw [sofa_segJ_eq] at z2 z6
  rw [hYD] at c2
  rw [hXB] at c6
  have f1 := segJ_self' (innerC θ K (θ - φ))
  have f2 := segJ_self' (innerC θ K φ)
  have f3 := segJ_comm' (vtxM D' (be (θ - φ) + π)) (innerC θ K (θ - φ))
  have f4 := segJ_comm' (innerC θ K' φ) (innerC θ K φ)
  unfold Qmix Qθ firstVarθ
  simp only [arcJ_eq_convJ, hXB, hYD]
  linarith

/-! ## The named statements and the reductions -/

/-- **Theorem 9.6.2, in the form used by Theorem 9.6.4**: the second variation of `Q_θ` along a
segment of `L_θ` is nonpositive. Since `Q_θ(P_λ) = (1−λ)²Q_θ(P) + λ(1−λ)M + λ²Q_θ(P*)`
(`Qθ_mix_expand`), `−d²Q_θ(P_λ)/dλ² = 2(M − Q_θ(P) − Q_θ(P*))`, and Theorem 9.6.2 writes it as
a sum of squares (9.4). This states `−d²Q_θ/dλ² ≥ 0`. -/
def Thm962Nonneg : Prop :=
  ∀ θ φ (K B D K' B' D' : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    InTriples θ φ K B D → InTriples θ φ K' B' D' →
      Qθ θ φ K B D + Qθ θ φ K' B' D' ≤ Qmix θ φ K B D K' B' D'

/-- **Theorem 9.6.4** (concavity of `Q_θ`): along every Minkowski segment between triples of
`L_θ`, `(1−λ) Q_θ(P) + λ Q_θ(P*) ≤ Q_θ(P_λ)`. -/
def Thm964Concave : Prop :=
  ∀ θ φ (K B D K' B' D' : Set ℝ²), 0 < θ → θ ≤ π / 2 → 0 < φ → φ < θ / 2 →
    InTriples θ φ K B D → InTriples θ φ K' B' D' → ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      (1 - l) * Qθ θ φ K B D + l * Qθ θ φ K' B' D' ≤
        Qθ θ φ (mix l K K') (mix l B B') (mix l D D')

/-- The convex bodies of a triple. -/
theorem triples_bodyK (hP : InTriples θ φ K B D) : IsConvexBody K :=
  ⟨hP.injCap.isCap.convex, hP.injCap.isCap.isCompact, hP.injCap.isCap.nonempty⟩

/-- **Theorem 9.6.4 from Theorem 9.6.2**: a quadratic with nonpositive second derivative is
concave. -/
theorem thm964Concave_of_thm962Nonneg (h : Thm962Nonneg) : Thm964Concave := by
  intro θ φ K B D K' B' D' hθ0 hθ1 hφ0 hφθ hP hP' l hl0 hl1
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  rw [Qθ_mix_expand (φ := φ) hs (triples_bodyK hP) (triples_bodyK hP') hP.body_B hP'.body_B hP.body_D hP'.body_D
    hl0 hl1]
  have h2 := h θ φ K B D K' B' D' hθ0 hθ1 hφ0 hφθ hP hP'
  have hll : 0 ≤ l * (1 - l) := mul_nonneg hl0 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 hll]

/-- **Theorem 9.6.2 from Theorem 9.6.4** (the converse, at `λ = 1/2`). -/
theorem thm962Nonneg_of_thm964Concave (h : Thm964Concave) : Thm962Nonneg := by
  intro θ φ K B D K' B' D' hθ0 hθ1 hφ0 hφθ hP hP'
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have h2 := h θ φ K B D K' B' D' hθ0 hθ1 hφ0 hφθ hP hP' (1 / 2) (by norm_num) (by norm_num)
  rw [Qθ_mix_expand (φ := φ) hs (triples_bodyK hP) (triples_bodyK hP') hP.body_B hP'.body_B hP.body_D hP'.body_D
    (by norm_num) (by norm_num)] at h2
  linarith

/-- **Theorem 9.6.4 with Proposition 9.6.5 gives `Thm964Prop965`** (Lemma 9.1.1, "conversely"):
concavity at `λ = 1/2` gives `Q_θ(P*) ≤ M − Q_θ(P) = Q_θ(P) + (M − 2Q_θ(P))`, and the linear
coefficient is `firstVarθ` by Proposition 9.6.5. -/
theorem thm964Prop965_of_thm964Concave (h : Thm964Concave) : Thm964Prop965 := by
  intro θ φ K B D hθ0 hθ1 hφ0 hφθ hP hXB hYD K' B' D' hP'
  have h2 := thm962Nonneg_of_thm964Concave h θ φ K B D K' B' D' hθ0 hθ1 hφ0 hφθ hP hP'
  have h3 := Qmix_sub_two_mul_Qθ hθ0 hθ1 hφ0 hφθ hP hXB hYD hP'
  linarith

theorem thm964Prop965_of_thm962Nonneg (h : Thm962Nonneg) : Thm964Prop965 :=
  thm964Prop965_of_thm964Concave (thm964Concave_of_thm962Nonneg h)

end AngledSofa.Acute.Conc96
