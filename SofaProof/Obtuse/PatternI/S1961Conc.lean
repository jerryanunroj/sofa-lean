import SofaProof.Obtuse.PatternI.S1961Quad

/-!
# Concavity, first variation and rigidity on the obtuse triples

For `π/2 < θ < π`, `0 < φ < θ/2` and the triples `L_θ = L_θ(φ, θ − φ)` of Definition 19.2.1:

* `QθI_mix_eq_poly`, `hasDerivWithinAt_QθI_mix`: along a Minkowski segment `P_λ` from `P` to
  `P*`, `Q_θ(P_λ) = Q_θ(P) + λ(M − 2Q_θ(P)) + λ²(Q_θ(P) + Q_θ(P*) − M)` (Proposition 9.6.1), so
  the first variation at `P` toward `P*` is `M − 2Q_θ(P)`.
* `triplesI_sosS_nonneg`, `cor1931_Qθ`: **Corollary 19.3.1** for `Q_θ` (with Theorem 9.6.2):
  `Q_θ` is concave on `L_θ`.
* `cor963I`: **Corollary 9.6.3** for obtuse `θ`: if the second variation along a segment of
  `L_θ` vanishes, the support differences of the caps are `x = v sin(θ − t)`, `y = −v sin t` on
  `[0, θ]`.
* `ae_xi_eq`, `ae_eta_eq`: (19.4) gives `ξ = sḞ`, `η = sĠ` ("Indeed (19.4) gives `ξ = sḞ`
  and `η = sĠ`", proof of Corollary 19.3.1), almost everywhere.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Acute.Conc96
open scoped RealInnerProductSpace Interval

variable {θ φ : ℝ} {K B D K' B' D' : Set ℝ²}

section Segment

variable (hθ1 : π / 2 < θ) (hθ2 : θ < π) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
  (hP : InTriplesI θ φ (θ - φ) K B D) (hP' : InTriplesI θ φ (θ - φ) K' B' D')

include hθ1 hθ2 hP hP' in
/-- `Q_θ` along a Minkowski segment of `L_θ` is a quadratic polynomial (Proposition 9.6.1). -/
theorem QθI_mix_eq_poly {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    QθI θ φ (θ - φ) (mix l K K') (mix l B B') (mix l D D') =
      QθI θ φ (θ - φ) K B D + l * (Qmix θ φ K B D K' B' D' - 2 * QθI θ φ (θ - φ) K B D) +
        l ^ 2 * (QθI θ φ (θ - φ) K B D + QθI θ φ (θ - φ) K' B' D' -
          Qmix θ φ K B D K' B' D') := by
  rw [QθI_mix_expand hθ1 hθ2 hP hP' hl.1 hl.2]
  ring

include hθ1 hθ2 hP hP' in
/-- **The first variation** of `Q_θ` at `P` toward `P*` is `M(P, P*) − 2Q_θ(P)`. -/
theorem hasDerivWithinAt_QθI_mix :
    HasDerivWithinAt (fun l => QθI θ φ (θ - φ) (mix l K K') (mix l B B') (mix l D D'))
      (Qmix θ φ K B D K' B' D' - 2 * QθI θ φ (θ - φ) K B D) (Icc 0 1) 0 := by
  set Q0 := QθI θ φ (θ - φ) K B D
  set M := Qmix θ φ K B D K' B' D'
  set C := QθI θ φ (θ - φ) K B D + QθI θ φ (θ - φ) K' B' D' - Qmix θ φ K B D K' B' D'
  have hpoly : HasDerivAt (fun l : ℝ => Q0 + l * (M - 2 * Q0) + l ^ 2 * C) (M - 2 * Q0) 0 := by
    have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (M - 2 * Q0)).const_add Q0
    have h2 := (hasDerivAt_pow 2 (0:ℝ)).mul_const C
    refine (h1.add h2).congr_deriv ?_
    simp
  refine hpoly.hasDerivWithinAt.congr (fun l hl => QθI_mix_eq_poly hθ1 hθ2 hP hP' hl) ?_
  exact QθI_mix_eq_poly hθ1 hθ2 hP hP' ⟨le_rfl, zero_le_one⟩

include hθ2 hφ0 hφθ hP hP' in
/-- **Theorem 9.6.2** on `L_θ`: the negative second variation is nonnegative. -/
theorem triplesI_sosS_nonneg :
    0 ≤ Conc96.Sq.sosS θ φ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
        (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π)) := by
  obtain ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr, c1, c2, c3, c4, c5, c6⟩ := triplesI_sos_data hP hP'
  exact SqI.sosS_nonneg' (by linarith [pi_pos]) hθ2 hφ0 hφθ hx hy hp hr c1 c2 c3 c4 c5 c6

include hθ1 hθ2 hφ0 hφθ hP hP' in
/-- `Q_θ(P) + Q_θ(P*) ≤ M(P, P*)` on `L_θ`. -/
theorem triplesI_Qmix_ge :
    QθI θ φ (θ - φ) K B D + QθI θ φ (θ - φ) K' B' D' ≤ Qmix θ φ K B D K' B' D' := by
  have h1 := two_mul_Qmix_subI hθ1 hθ2 hφ0 hφθ hP hP'
  have h2 := triplesI_sosS_nonneg hθ2 hφ0 hφθ hP hP'
  linarith

include hθ1 hθ2 hφ0 hφθ hP hP' in
/-- **Corollary 19.3.1** (for `Q_θ`): `Q_θ` is concave along every Minkowski segment of
`L_θ(φ, θ − φ)`, `π/2 < θ < π`. -/
theorem cor1931_Qθ :
    ConcaveOn ℝ (Icc 0 1)
      (fun l => QθI θ φ (θ - φ) (mix l K K') (mix l B B') (mix l D D')) := by
  have hC := triplesI_Qmix_ge hθ1 hθ2 hφ0 hφθ hP hP'
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ Icc (0:ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hxy ⊢
  rw [QθI_mix_eq_poly hθ1 hθ2 hP hP' hx, QθI_mix_eq_poly hθ1 hθ2 hP hP' hy,
    QθI_mix_eq_poly hθ1 hθ2 hP hP' hxy]
  obtain rfl : b = 1 - a := by linarith
  have key := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
  nlinarith

include hθ1 hθ2 hφ0 hφθ hP hP' in
/-- **Corollary 9.6.3** (rigidity of the triple functional) for `π/2 < θ < π`: if the second
variation along the segment from `P` to `P*` vanishes, `M = Q_θ(P) + Q_θ(P*)`, then for some
`v`, `x = h_{K*} ∘ α − h_K ∘ α = v sin(θ − t)` and `y = h_{K*} ∘ β − h_K ∘ β = −v sin t` on
`[0, θ]`. -/
theorem cor963I
    (h0 : Qmix θ φ K B D K' B' D' = QθI θ φ (θ - φ) K B D + QθI θ φ (θ - φ) K' B' D') :
    ∃ v : ℝ, ∀ t ∈ Icc 0 θ,
      dS K K' (al θ t) = v * sin (θ - t) ∧ dS K K' (be t) = -(v * sin t) := by
  have hpi := pi_pos
  have h1 := two_mul_Qmix_subI hθ1 hθ2 hφ0 hφθ hP hP'
  obtain ⟨Lx, Ly, Lp, Lr, hx, hy, hp, hr, c1, c2, c3, c4, c5, c6⟩ := triplesI_sos_data hP hP'
  have hz : Conc96.Sq.sosS θ φ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
      (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π)) = 0 := by
    rw [← h1, h0]; ring
  have hsq := SqI.coreSquaresVanish_of_sosS_eq_zero (m := φ) (by linarith) hθ2 hφ0 hφθ
    ⟨le_rfl, by linarith⟩ hx hy hp hr c1 c2 c3 c4 c5 c6 hz
  refine lemma844_split (by linarith) hθ2 hφ0 le_rfl (by linarith)
    (fun s t => Conc96.Sq.ac_of_lipschitz hx s t) (fun s t => Conc96.Sq.ac_of_lipschitz hy s t)
    ?_ ?_ c1 c2 hsq
  · filter_upwards [hx.ae_differentiableAt] with t ht using ht.hasDerivAt
  · filter_upwards [hy.ae_differentiableAt] with t ht using ht.hasDerivAt

end Segment

/-! ## The arm changes -/

section Arms

variable (hs : sin θ ≠ 0) (hK : IsCompact K) (hKne : K.Nonempty) (hK' : IsCompact K')
  (hK'ne : K'.Nonempty)
include hs hK hKne hK' hK'ne

/-- `ξ = s Ḟ`: the `α`-arm square of (9.4) is `s` times the change of the arm `F`, a.e. -/
theorem ae_xi_eq : ∀ᵐ t, (dS K K' (be t) - cos θ * dS K K' (al θ t)) / sin θ -
      deriv (fun t => dS K K' (al θ t)) t = sin θ * (armF θ K' t - armF θ K t) := by
  filter_upwards [(countable_excAt_add hK hKne hK' hK'ne (π / 2 - θ)).ae_notMem volume]
    with t ht
  have hd : deriv (fun t => dS K K' (al θ t)) t = dE K K' (al θ t) :=
    deriv_dS_add hK hKne hK' hK'ne ht
  obtain ⟨h0, h0'⟩ := notMem_excAt (A := K) (A' := K') (ψ := al θ t) ht
  have hq := inner_dq_v_al (K := K) (K' := K') hs t
  rw [inner_sub_left] at hq
  have e : ∀ a b : ℝ, sin θ * (a / sin θ - b / sin θ) = a - b := fun a b => by field_simp
  rw [hd]
  unfold armF dE
  unfold edgeLength at h0 h0'
  rw [e]
  linarith

/-- `η = s Ġ`: the `β`-arm square of (9.4) is `s` times the change of the arm `G`, a.e. -/
theorem ae_eta_eq : ∀ᵐ t, deriv (fun t => dS K K' (be t)) t +
      (dS K K' (al θ t) - cos θ * dS K K' (be t)) / sin θ =
      sin θ * (armG θ K' t - armG θ K t) := by
  filter_upwards [(countable_excAt_add hK hKne hK' hK'ne (π / 2)).ae_notMem volume] with t ht
  have hd : deriv (fun t => dS K K' (be t)) t = dE K K' (be t) :=
    deriv_dS_add hK hKne hK' hK'ne ht
  have hq := inner_dq_v_be (K := K) (K' := K') hs t
  rw [inner_sub_left] at hq
  have e : ∀ a b : ℝ, sin θ * (a / sin θ - b / sin θ) = a - b := fun a b => by field_simp
  rw [hd]
  unfold armG dE
  rw [e]
  have : (dS K K' (al θ t) - cos θ * dS K K' (be t)) / sin θ =
      -((cos θ * dS K K' (be t) - dS K K' (al θ t)) / sin θ) := by ring
  rw [this, ← hq]
  ring

end Arms

end AngledSofa.Obtuse.PatternI
