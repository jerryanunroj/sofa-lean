import SofaProof.Acute.Conc96Main
import SofaProof.Acute.Conc96Squares
import SofaProof.Acute.SupportArea

/-!
# Theorem 9.6.2: the second variation of `Q_θ` in support data

For two triples `P = (K, B, D)` and `P* = (K*, B*, D*)` of `L_θ`, write `δ` for the change of
each support function and

  `x = δh_K ∘ α`, `y = δh_K ∘ β`, `ϖ = δh_B ∘ (α + π)`, `ϱ = δh_D ∘ (β + π)`.

The second variation of `λ ↦ Q_θ(P_λ)` along the Minkowski segment is
`−d²Q_θ/dλ² = 2(M(P, P*) − Q_θ(P) − Q_θ(P*))` (`Qθ_mix_expand`). This file proves
(`two_mul_Qmix_sub`) that it equals the quadratic expression `Sq.sosS θ φ x y ϖ ϱ` of the proof of
Theorem 9.6.2, which is Proposition 9.6.1 in polarized form:

* the cap term is `∫_{−π/2}^{3π/2} E(δh_K)` with `E(p) = p'² − p²` (Lemma 8.3.2 in polarized form);
  the two side gaps give `−cot θ (x(0)² + y(θ)²)`;
* the tails give `∫_φ^θ E(ϖ) + ∫_0^χ E(ϱ)`, by the mixed closed form of `∫ h_A dσ_B`
  (sofa-formal's `integral_Ioo_supportFn_sigmaK`), together with the cut segments, which lie on
  common support lines by the wall equalities and give `(x z_α)(φ) − (y z_β)(χ)`;
* the core gives `∫_φ^χ w × w'`.

With the sum of squares (`Sq.sosS_nonneg`) this proves `Thm962Nonneg` and so `Thm964Prop965`.
-/

noncomputable section

namespace AngledSofa.Acute.Conc96

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace Interval

variable {θ φ : ℝ} {A A' K B D K' B' D' : Set ℝ²}

/-! ## Changes of support data -/

/-- The change `δh = h_{A'} − h_A` of the support function. -/
def dS (A A' : Set ℝ²) (ψ : ℝ) : ℝ := supportFn A' ψ - supportFn A ψ

/-- The change `δe⁺ = e⁺_{A'} − e⁺_A`. -/
def dE (A A' : Set ℝ²) (ψ : ℝ) : ℝ := edgeMax A' ψ - edgeMax A ψ

/-- The change `δe⁻ = e⁻_{A'} − e⁻_A`. -/
def dM (A A' : Set ℝ²) (ψ : ℝ) : ℝ := edgeMin A' ψ - edgeMin A ψ

section Body

variable (hA : IsCompact A) (hAne : A.Nonempty) (hA' : IsCompact A') (hA'ne : A'.Nonempty)
include hA hAne hA' hA'ne

theorem lipschitz_dS_add (c : ℝ) :
    ∃ L : NNReal, LipschitzWith L (fun t => dS A A' (t + c)) := by
  obtain ⟨L1, h1⟩ := lipschitzWith_supportFn_add hA hAne c
  obtain ⟨L2, h2⟩ := lipschitzWith_supportFn_add hA' hA'ne c
  exact ⟨L2 + L1, h2.sub h1⟩

theorem lipschitz_dS : ∃ L : NNReal, LipschitzWith L (dS A A') := by
  obtain ⟨L, h⟩ := lipschitz_dS_add hA hAne hA' hA'ne 0
  exact ⟨L, by simpa using h⟩

/-- The exceptional angles: atoms of `σ_A` or `σ_{A'}`. -/
def excAt (A A' : Set ℝ²) : Set ℝ := {ψ | edgeLength A ψ ≠ 0} ∪ {ψ | edgeLength A' ψ ≠ 0}

omit hA hAne hA' hA'ne in
theorem notMem_excAt {ψ : ℝ} (h : ψ ∉ excAt A A') :
    edgeLength A ψ = 0 ∧ edgeLength A' ψ = 0 := by
  simp only [excAt, mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact h

theorem countable_excAt : (excAt A A').Countable :=
  (countable_edgeLength_ne_zero hA hAne).union (countable_edgeLength_ne_zero hA' hA'ne)

theorem hasDerivAt_dS {ψ : ℝ} (h : ψ ∉ excAt A A') : HasDerivAt (dS A A') (dE A A' ψ) ψ := by
  obtain ⟨h0, h0'⟩ := notMem_excAt h
  exact (hasDerivAt_supportFn_of_edgeLength_eq_zero hA' hA'ne h0').sub
    (hasDerivAt_supportFn_of_edgeLength_eq_zero hA hAne h0)

/-- Off a countable set, `(δh ∘ (· + c))' = δe⁺ ∘ (· + c)`. -/
theorem deriv_dS_add {c t : ℝ} (h : t + c ∉ excAt A A') :
    deriv (fun s => dS A A' (s + c)) t = dE A A' (t + c) := by
  rw [deriv_comp_add_const]
  exact (hasDerivAt_dS hA hAne hA' hA'ne h).deriv

theorem countable_excAt_add (c : ℝ) : {t : ℝ | t + c ∈ excAt A A'}.Countable :=
  (countable_excAt hA hAne hA' hA'ne).preimage (add_left_injective c)

theorem ae_deriv_dS : ∀ᵐ ψ, deriv (dS A A') ψ = dE A A' ψ := by
  filter_upwards [(countable_excAt hA hAne hA' hA'ne).ae_notMem volume] with ψ hψ
  exact (hasDerivAt_dS hA hAne hA' hA'ne hψ).deriv

/-- The polarization of `∫ (h_A h_B − e⁺_A e⁺_B)`. -/
theorem integral_polar (a b : ℝ) :
    2 * (∫ t in a..b, (supportFn A t * supportFn A' t - edgeMax A t * edgeMax A' t)) -
        (∫ t in a..b, (supportFn A t * supportFn A t - edgeMax A t * edgeMax A t)) -
        (∫ t in a..b, (supportFn A' t * supportFn A' t - edgeMax A' t * edgeMax A' t)) =
      ∫ t in a..b, (deriv (dS A A') t ^ 2 - dS A A' t ^ 2) := by
  have i1 := intervalIntegrable_volB hA hAne hA' hA'ne a b
  have i2 := intervalIntegrable_volB hA hAne hA hAne a b
  have i3 := intervalIntegrable_volB hA' hA'ne hA' hA'ne a b
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i1.const_mul 2) i2,
    ← intervalIntegral.integral_sub ((i1.const_mul 2).sub i2) i3]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_deriv_dS hA hAne hA' hA'ne] with t ht _
  rw [ht, dS, dE]
  ring

/-- The polarization of the convex-arc form (Theorem 9.3.1 with the mixed closed form). -/
theorem convB_polar {a b : ℝ} (hab : a < b) :
    2 * (Sofa.convB a b A A' + Sofa.convB a b A' A - Sofa.convB a b A A -
        Sofa.convB a b A' A') =
      -(dS A A' b * dM A A' b) + dS A A' a * dE A A' a +
        ∫ t in a..b, (deriv (dS A A') t ^ 2 - dS A A' t ^ 2) := by
  have e1 := integral_Ioo_supportFn_sigmaK hA hAne hA' hA'ne hab
  have e2 := integral_Ioo_supportFn_sigmaK hA' hA'ne hA hAne hab
  have e3 := integral_Ioo_supportFn_sigmaK hA hAne hA hAne hab
  have e4 := integral_Ioo_supportFn_sigmaK hA' hA'ne hA' hA'ne hab
  have hsym : ∫ t in a..b, (supportFn A' t * supportFn A t - edgeMax A' t * edgeMax A t) =
      ∫ t in a..b, (supportFn A t * supportFn A' t - edgeMax A t * edgeMax A' t) := by
    congr 1; funext t; ring
  rw [hsym] at e2
  have hp := integral_polar hA hAne hA' hA'ne a b
  unfold Sofa.convB
  rw [e1, e2, e3, e4, ← hp]
  unfold dS dE dM
  ring

end Body

/-! ## Substitution and the side gaps -/

/-- `∫_a^b E(g) = ∫_{a−c}^{b−c} E(g(· + c))`. -/
theorem integral_E_shift (g : ℝ → ℝ) (a b c : ℝ) :
    ∫ ψ in a..b, (deriv g ψ ^ 2 - g ψ ^ 2) =
      ∫ t in (a - c)..(b - c), (deriv (fun s => g (s + c)) t ^ 2 - g (t + c) ^ 2) := by
  simp only [deriv_comp_add_const]
  rw [intervalIntegral.integral_comp_add_right (fun ψ => deriv g ψ ^ 2 - g ψ ^ 2) c,
    sub_add_cancel, sub_add_cancel]

/-- `∫_a^b E(X cos)` for a function equal to `X cos` on `[a, b]`. -/
theorem integral_E_cos {g : ℝ → ℝ} {X a b : ℝ} (hab : a ≤ b)
    (hg : ∀ ψ ∈ Icc a b, g ψ = X * cos ψ) :
    ∫ ψ in a..b, (deriv g ψ ^ 2 - g ψ ^ 2) = X ^ 2 * (sin a * cos a - sin b * cos b) := by
  have hae : ∀ᵐ ψ, ψ ∈ Ι a b → deriv g ψ ^ 2 - g ψ ^ 2 =
      X ^ 2 * (sin ψ ^ 2 - cos ψ ^ 2) := by
    filter_upwards [(countable_singleton b).ae_notMem volume] with ψ hb hψ
    rw [uIoc_of_le hab] at hψ
    have hψb : ψ < b := lt_of_le_of_ne hψ.2 (by simpa using hb)
    have hev : g =ᶠ[𝓝 ψ] fun s => X * cos s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hψ.1 hψb) fun s hs => hg s ⟨hs.1.le, hs.2.le⟩
    have hd : HasDerivAt g (X * -sin ψ) ψ :=
      ((hasDerivAt_cos ψ).const_mul X).congr_of_eventuallyEq hev
    rw [hd.deriv, hg ψ ⟨hψ.1.le, hψ.2⟩]
    ring
  rw [intervalIntegral.integral_congr_ae hae]
  have hF : ∀ ψ ∈ uIcc a b, HasDerivAt (fun s => -(X ^ 2 * (sin s * cos s)))
      (X ^ 2 * (sin ψ ^ 2 - cos ψ ^ 2)) ψ := by
    intro ψ _
    have h1 : HasDerivAt (fun s => sin s * cos s) (cos ψ * cos ψ + sin ψ * -sin ψ) ψ :=
      (hasDerivAt_sin ψ).mul (hasDerivAt_cos ψ)
    have h2 : HasDerivAt (fun s => -(X ^ 2 * (sin s * cos s)))
        (-(X ^ 2 * (cos ψ * cos ψ + sin ψ * -sin ψ))) ψ := (h1.const_mul (X ^ 2)).neg
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun ψ => X ^ 2 * (sin ψ ^ 2 - cos ψ ^ 2)).intervalIntegrable a b)]
  ring

/-- `integral_E_shift` for a function given as a translate. -/
theorem integral_E_shift' (g p : ℝ → ℝ) (a b c : ℝ) (hp : ∀ t, p t = g (t + c)) :
    ∫ ψ in a..b, (deriv g ψ ^ 2 - g ψ ^ 2) =
      ∫ t in (a - c)..(b - c), (deriv p t ^ 2 - p t ^ 2) := by
  have : p = fun s => g (s + c) := funext hp
  subst this
  exact integral_E_shift g a b c

section Gaps

variable (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K)
include hθ0 hθ1 hK

/-- On the right side gap `[−π/2, α(0)]`, `h_K = X cos`. -/
theorem capθ_gapR : ∃ X : ℝ, ∀ ψ ∈ Icc (-(π / 2)) (al θ 0), supportFn K ψ = X * cos ψ := by
  have hpi := pi_pos
  obtain ⟨p, hp, hpa, hp1⟩ := capθ_exists_cornerR hθ0 hθ1 hK
  have ha : ⟪p, u (-(π / 2))⟫ = supportFn K (-(π / 2)) := by
    have h2 := supportFn_add_two_pi K (-(π / 2))
    rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring, hK.supp_floor] at h2
    rw [← h2, inner_eq, u_coord_zero, u_coord_one, cos_neg, sin_neg, cos_pi_div_two,
      sin_pi_div_two, hp1]
    ring
  refine ⟨p 0, fun ψ hψ => ?_⟩
  rw [supportFn_eq_of_wedge hK.isCompact hK.nonempty hp (by simp only [al]; linarith)
    (by simp only [al]; linarith) ha hpa hψ, inner_eq, u_coord_zero, u_coord_one, hp1]
  ring

/-- On the left side gap `[β(θ), 3π/2]`, `h_K = X cos`. -/
theorem capθ_gapL : ∃ X : ℝ, ∀ ψ ∈ Icc (be θ) (3 * π / 2), supportFn K ψ = X * cos ψ := by
  have hpi := pi_pos
  obtain ⟨p, hp, hpa, hp1⟩ := capθ_exists_cornerL hθ0 hθ1 hK
  have hb : ⟪p, u (3 * π / 2)⟫ = supportFn K (3 * π / 2) := by
    rw [hK.supp_floor, inner_u_three_pi_div_two, hp1, neg_zero]
  refine ⟨p 0, fun ψ hψ => ?_⟩
  rw [supportFn_eq_of_wedge hK.isCompact hK.nonempty hp (by simp only [be]; linarith)
    (by simp only [be]; linarith) hpa hb hψ, inner_eq, u_coord_zero, u_coord_one, hp1]
  ring

end Gaps

/-- **The cap term** (Lemma 8.3.2 in polarized form, with the side gaps):
`2V(K, K*) − |K|₂ − |K*|₂ = ∫₀^θ (E(x) + E(y)) − cot θ (x(0)² + y(θ)²)`. -/
theorem volB_polar (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hK : IsCapθ θ θ K) (hK' : IsCapθ θ θ K') :
    2 * volB K K' - volB K K - volB K' K' =
      (∫ t in (0:ℝ)..θ, (deriv (fun t => dS K K' (al θ t)) t ^ 2 - dS K K' (al θ t) ^ 2)) +
        (∫ t in (0:ℝ)..θ, (deriv (fun t => dS K K' (be t)) t ^ 2 - dS K K' (be t) ^ 2)) -
        cos θ / sin θ * (dS K K' (al θ 0) ^ 2 + dS K K' (be θ) ^ 2) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hKc := hK.isCompact
  have hKne := hK.nonempty
  have hK'c := hK'.isCompact
  have hK'ne := hK'.nonempty
  obtain ⟨L, hL⟩ := lipschitz_dS hKc hKne hK'c hK'ne
  have iE := Sq.intervalIntegrable_E hL
  unfold volB
  rw [integral_polar hKc hKne hK'c hK'ne, show -(π / 2) + 2 * π = 3 * π / 2 by ring]
  rw [← intervalIntegral.integral_add_adjacent_intervals (iE _ (al θ 0)) (iE (al θ 0) _),
    ← intervalIntegral.integral_add_adjacent_intervals (iE (al θ 0) (π / 2)) (iE (π / 2) _),
    ← intervalIntegral.integral_add_adjacent_intervals (iE (π / 2) (be θ)) (iE (be θ) _)]
  obtain ⟨X, hX⟩ := capθ_gapR hθ0 hθ1 hK
  obtain ⟨X', hX'⟩ := capθ_gapR hθ0 hθ1 hK'
  obtain ⟨Y, hY⟩ := capθ_gapL hθ0 hθ1 hK
  obtain ⟨Y', hY'⟩ := capθ_gapL hθ0 hθ1 hK'
  have hal : -(π / 2) ≤ al θ 0 := by simp only [al]; linarith
  have hbe : be θ ≤ 3 * π / 2 := by simp only [be]; linarith
  have g1 := integral_E_cos (g := dS K K') (X := X' - X) hal fun ψ hψ => by
    rw [dS, hX ψ hψ, hX' ψ hψ]; ring
  have g2 := integral_E_cos (g := dS K K') (X := Y' - Y) hbe fun ψ hψ => by
    rw [dS, hY ψ hψ, hY' ψ hψ]; ring
  have x0 : dS K K' (al θ 0) = (X' - X) * sin θ := by
    rw [dS, hX _ ⟨hal, le_rfl⟩, hX' _ ⟨hal, le_rfl⟩]
    simp only [al, zero_add, cos_pi_div_two_sub]; ring
  have yθ : dS K K' (be θ) = -((Y' - Y) * sin θ) := by
    rw [dS, hY _ ⟨le_rfl, hbe⟩, hY' _ ⟨le_rfl, hbe⟩]
    simp only [be, cos_add_pi_div_two]; ring
  have a1 := integral_E_shift' (dS K K') (fun t => dS K K' (al θ t)) (al θ 0) (π / 2)
    (π / 2 - θ) fun t => rfl
  have a2 := integral_E_shift' (dS K K') (fun t => dS K K' (be t)) (π / 2) (be θ)
    (π / 2) fun t => rfl
  rw [show al θ 0 - (π / 2 - θ) = 0 by simp only [al]; ring,
    show π / 2 - (π / 2 - θ) = θ by ring] at a1
  rw [show π / 2 - π / 2 = (0:ℝ) by ring, show be θ - π / 2 = θ by simp only [be]; ring] at a2
  rw [g1, g2, a1, a2, x0, yθ]
  have e1 : sin (al θ 0) = cos θ := by simp only [al, zero_add, sin_pi_div_two_sub]
  have e2 : cos (al θ 0) = sin θ := by simp only [al, zero_add, cos_pi_div_two_sub]
  have e3 : sin (be θ) = cos θ := by simp only [be, sin_add_pi_div_two]
  have e4 : cos (be θ) = -sin θ := by simp only [be, cos_add_pi_div_two]
  have e5 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  rw [e1, e2, e3, e4, e5, sin_neg, cos_neg, cos_pi_div_two]
  field_simp
  ring

/-! ## The tails -/

/-- **The tail `B`** (Theorem 9.3.1 in polarized form, with the floor end). -/
theorem tailB_polar (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    2 * (Sofa.convB (al θ φ + π) (3 * π / 2) B B' + Sofa.convB (al θ φ + π) (3 * π / 2) B' B -
        Sofa.convB (al θ φ + π) (3 * π / 2) B B - Sofa.convB (al θ φ + π) (3 * π / 2) B' B') =
      dS B B' (al θ φ + π) * dE B B' (al θ φ + π) +
        ∫ t in φ..θ, (deriv (fun t => dS B B' (al θ t + π)) t ^ 2 - dS B B' (al θ t + π) ^ 2) := by
  have hpi := pi_pos
  have hab : al θ φ + π < 3 * π / 2 := by simp only [al]; linarith
  rw [convB_polar hP.body_B.isCompact hP.body_B.nonempty hP'.body_B.isCompact
    hP'.body_B.nonempty hab]
  have h0 : dS B B' (3 * π / 2) = 0 := by rw [dS, triples_B_floor hP, triples_B_floor hP', sub_self]
  have a1 := integral_E_shift' (dS B B') (fun t => dS B B' (al θ t + π)) (al θ φ + π) (3 * π / 2)
    (π / 2 - θ + π) fun t => by simp only [al]; ring_nf
  rw [show al θ φ + π - (π / 2 - θ + π) = φ by simp only [al]; ring,
    show 3 * π / 2 - (π / 2 - θ + π) = θ by ring] at a1
  rw [h0, a1]
  ring

/-- **The tail `D`** (Theorem 9.3.1 in polarized form, with the floor end). -/
theorem tailD_polar (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    2 * (Sofa.convB (3 * π / 2) (be (θ - φ) + π) D D' +
        Sofa.convB (3 * π / 2) (be (θ - φ) + π) D' D -
        Sofa.convB (3 * π / 2) (be (θ - φ) + π) D D -
        Sofa.convB (3 * π / 2) (be (θ - φ) + π) D' D') =
      -(dS D D' (be (θ - φ) + π) * dM D D' (be (θ - φ) + π)) +
        ∫ t in (0:ℝ)..(θ - φ), (deriv (fun t => dS D D' (be t + π)) t ^ 2 -
          dS D D' (be t + π) ^ 2) := by
  have hpi := pi_pos
  have hab : 3 * π / 2 < be (θ - φ) + π := by simp only [be]; linarith
  rw [convB_polar hP.body_D.isCompact hP.body_D.nonempty hP'.body_D.isCompact
    hP'.body_D.nonempty hab]
  have h0 : dS D D' (3 * π / 2) = 0 := by rw [dS, triples_D_floor hP, triples_D_floor hP', sub_self]
  have a1 := integral_E_shift' (dS D D') (fun t => dS D D' (be t + π)) (3 * π / 2)
    (be (θ - φ) + π) (π / 2 + π) fun t => by simp only [be]; ring_nf
  rw [show 3 * π / 2 - (π / 2 + π) = 0 by ring,
    show be (θ - φ) + π - (π / 2 + π) = θ - φ by simp only [be]; ring] at a1
  rw [h0, a1]
  ring

/-! ## The cut segments -/

theorem cross_frame' (p q : ℝ²) (ψ : ℝ) :
    Acute.cross p q = ⟪p, u ψ⟫ * ⟪q, v ψ⟫ - ⟪p, v ψ⟫ * ⟪q, u ψ⟫ := by
  simp only [Acute.cross, inner_eq, u_coord_zero, u_coord_one, v_coord_zero, v_coord_one]
  linear_combination (-(p 0 * q 1 - p 1 * q 0)) * sin_sq_add_cos_sq ψ

theorem v_add_pi' (ψ : ℝ) : v (ψ + π) = -v ψ := by
  ext i; fin_cases i <;> simp [v_coord_zero, v_coord_one, sin_add_pi, cos_add_pi]

theorem segJ_polar (p p' q q' : ℝ²) :
    Acute.segJ p q' + Acute.segJ p' q - Acute.segJ p q - Acute.segJ p' q' =
      -((1 / 2) * Acute.cross (p' - p) (q' - q)) := by
  unfold Acute.segJ
  simp only [cross_sub_left, cross_sub_right]
  ring

section Corner

variable (hs : sin θ ≠ 0)
include hs

/-- The change of the inner corner `δq = δy`, in the `α`-frame and the `β`-frame. -/
theorem inner_dq_u_al (t : ℝ) :
    ⟪innerC θ K' t - innerC θ K t, u (al θ t)⟫ = dS K K' (al θ t) := by
  simp only [innerC, sub_sub_sub_cancel_right, inner_sub_left, inner_outerC_u_al hs, dS]

theorem inner_dq_u_be (t : ℝ) :
    ⟪innerC θ K' t - innerC θ K t, u (be t)⟫ = dS K K' (be t) := by
  simp only [innerC, sub_sub_sub_cancel_right, inner_sub_left, inner_outerC_u_be hs, dS]

theorem inner_dq_v_al (t : ℝ) :
    ⟪innerC θ K' t - innerC θ K t, v (al θ t)⟫ =
      (dS K K' (be t) - cos θ * dS K K' (al θ t)) / sin θ := by
  simp only [innerC, sub_sub_sub_cancel_right, inner_sub_left, inner_outerC_v_al hs, dS]
  ring

theorem inner_dq_v_be (t : ℝ) :
    ⟪innerC θ K' t - innerC θ K t, v (be t)⟫ =
      (cos θ * dS K K' (be t) - dS K K' (al θ t)) / sin θ := by
  simp only [innerC, sub_sub_sub_cancel_right, inner_sub_left, inner_outerC_v_be hs, dS]
  ring

/-- **The cut of `B`**: the segment terms with the arc end give `(x z_α)(φ)`. -/
theorem segB_polar (hw : dS B B' (al θ φ + π) = -dS K K' (al θ φ)) :
    2 * (Acute.segJ (innerC θ K φ) (vtxP B' (al θ φ + π)) +
        Acute.segJ (innerC θ K' φ) (vtxP B (al θ φ + π)) -
        Acute.segJ (innerC θ K φ) (vtxP B (al θ φ + π)) -
        Acute.segJ (innerC θ K' φ) (vtxP B' (al θ φ + π))) +
      dS B B' (al θ φ + π) * dE B B' (al θ φ + π) =
      dS K K' (al θ φ) * ((dS K K' (be φ) - cos θ * dS K K' (al θ φ)) / sin θ) := by
  have q1 : ⟪innerC θ K' φ - innerC θ K φ, u (al θ φ + π)⟫ = -dS K K' (al θ φ) := by
    rw [u_add_pi, inner_neg_right, inner_dq_u_al hs]
  have q2 : ⟪innerC θ K' φ - innerC θ K φ, v (al θ φ + π)⟫ =
      -((dS K K' (be φ) - cos θ * dS K K' (al θ φ)) / sin θ) := by
    rw [v_add_pi', inner_neg_right, inner_dq_v_al hs]
  have X1 : ⟪vtxP B' (al θ φ + π) - vtxP B (al θ φ + π), u (al θ φ + π)⟫ =
      dS B B' (al θ φ + π) := by rw [inner_sub_left, inner_vtxP_u, inner_vtxP_u]; rfl
  have X2 : ⟪vtxP B' (al θ φ + π) - vtxP B (al θ φ + π), v (al θ φ + π)⟫ =
      dE B B' (al θ φ + π) := by rw [inner_sub_left, inner_vtxP_v, inner_vtxP_v]; rfl
  rw [segJ_polar, cross_frame' _ _ (al θ φ + π), q1, q2, X1, X2, hw]
  ring

/-- **The cut of `D`**: the segment terms with the arc end give `−(y z_β)(χ)`. -/
theorem segD_polar (hw : dS D D' (be (θ - φ) + π) = -dS K K' (be (θ - φ))) :
    2 * (Acute.segJ (vtxM D (be (θ - φ) + π)) (innerC θ K' (θ - φ)) +
        Acute.segJ (vtxM D' (be (θ - φ) + π)) (innerC θ K (θ - φ)) -
        Acute.segJ (vtxM D (be (θ - φ) + π)) (innerC θ K (θ - φ)) -
        Acute.segJ (vtxM D' (be (θ - φ) + π)) (innerC θ K' (θ - φ))) -
      dS D D' (be (θ - φ) + π) * dM D D' (be (θ - φ) + π) =
      -(dS K K' (be (θ - φ)) *
        ((cos θ * dS K K' (be (θ - φ)) - dS K K' (al θ (θ - φ))) / sin θ)) := by
  have q1 : ⟪innerC θ K' (θ - φ) - innerC θ K (θ - φ), u (be (θ - φ) + π)⟫ =
      -dS K K' (be (θ - φ)) := by
    rw [u_add_pi, inner_neg_right, inner_dq_u_be hs]
  have q2 : ⟪innerC θ K' (θ - φ) - innerC θ K (θ - φ), v (be (θ - φ) + π)⟫ =
      -((cos θ * dS K K' (be (θ - φ)) - dS K K' (al θ (θ - φ))) / sin θ) := by
    rw [v_add_pi', inner_neg_right, inner_dq_v_be hs]
  have X1 : ⟪vtxM D' (be (θ - φ) + π) - vtxM D (be (θ - φ) + π), u (be (θ - φ) + π)⟫ =
      dS D D' (be (θ - φ) + π) := by rw [inner_sub_left, inner_vtxM_u, inner_vtxM_u]; rfl
  have X2 : ⟪vtxM D' (be (θ - φ) + π) - vtxM D (be (θ - φ) + π), v (be (θ - φ) + π)⟫ =
      dM D D' (be (θ - φ) + π) := by rw [inner_sub_left, inner_vtxM_v, inner_vtxM_v]; rfl
  rw [segJ_polar, cross_frame' _ _ (be (θ - φ) + π), q1, q2, X1, X2, hw]
  ring

end Corner

/-! ## The core -/

theorem armGp_eq (hs : sin θ ≠ 0) (t : ℝ) :
    armGp θ K t = edgeMax K (be t) - (supportFn K (be t) * cos θ - supportFn K (al θ t)) / sin θ := by
  rw [armGp, inner_sub_left, inner_vtxP_v, inner_outerC_v_be hs]

theorem armFp_eq (hs : sin θ ≠ 0) (t : ℝ) :
    armFp θ K t = (supportFn K (be t) - supportFn K (al θ t) * cos θ) / sin θ -
      edgeMax K (al θ t) := by
  rw [armFp, inner_sub_left, inner_vtxP_v, inner_outerC_v_al hs]

/-- `δq × δq' = w × w'` in support data (with `e⁺` for the derivatives). -/
theorem cross_dq_dD (hs : sin θ ≠ 0) (t : ℝ) :
    Acute.cross (innerC θ K' t - innerC θ K t) (innerD θ K' t - innerD θ K t) =
      (dS K K' (al θ t) ^ 2 + dS K K' (be t) ^ 2 -
          2 * cos θ * dS K K' (al θ t) * dS K K' (be t) +
          sin θ * (dS K K' (al θ t) * dE K K' (be t) - dE K K' (al θ t) * dS K K' (be t))) /
        sin θ ^ 2 := by
  rw [cross_sub_right, cross_innerD, cross_innerD, inner_dq_u_al hs, inner_dq_u_be hs,
    armGp_eq hs, armGp_eq hs, armFp_eq hs, armFp_eq hs]
  unfold dS dE
  field_simp
  ring

/-- **The core term** (Lemma 9.3.3 in polarized form): `2(J(q_K) + J(q_{K*}) − M_core) = ∫ δq × δq'`. -/
theorem core_polar (hs : 0 < sin θ) (hK : IsCompact K) (hKne : K.Nonempty) (hK' : IsCompact K')
    (hK'ne : K'.Nonempty) (p q : ℝ) :
    2 * (curveJ (innerC θ K) p q + curveJ (innerC θ K') p q - cornB θ K K' p q) =
      ∫ t in p..q, Acute.cross (innerC θ K' t - innerC θ K t) (innerD θ K' t - innerD θ K t) := by
  have cK := continuous_innerC hK hKne θ
  have cK' := continuous_innerC hK' hK'ne θ
  have i1 := intervalIntegrable_cross_innerD hs hK hKne cK p q
  have i2 := intervalIntegrable_cross_innerD hs hK' hK'ne cK' p q
  have i3 := intervalIntegrable_cross_innerD hs hK' hK'ne cK p q
  have i4 := intervalIntegrable_cross_innerD hs hK hKne cK' p q
  have h : ∫ t in p..q, Acute.cross (innerC θ K' t - innerC θ K t) (innerD θ K' t - innerD θ K t) =
      (∫ t in p..q, Acute.cross (innerC θ K t) (innerD θ K t)) +
        (∫ t in p..q, Acute.cross (innerC θ K' t) (innerD θ K' t)) -
        ∫ t in p..q, (Acute.cross (innerC θ K t) (innerD θ K' t) +
          Acute.cross (innerC θ K' t) (innerD θ K t)) := by
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_sub (i1.add i2)
      (i3.add i4)]
    congr 1; funext t
    simp only [cross_sub_left, cross_sub_right]
    ring
  rw [h, curveJ_innerC_eq hs.ne' hK hKne, curveJ_innerC_eq hs.ne' hK' hK'ne, cornB]
  ring

/-- The core term equals `∫ w × w'` with the derivatives of the support data. -/
theorem core_polar_W (hs : 0 < sin θ) (hK : IsCompact K) (hKne : K.Nonempty) (hK' : IsCompact K')
    (hK'ne : K'.Nonempty) (p q : ℝ) :
    2 * (curveJ (innerC θ K) p q + curveJ (innerC θ K') p q - cornB θ K K' p q) =
      ∫ t in p..q, Sq.W θ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t)) t := by
  rw [core_polar hs hK hKne hK' hK'ne]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_excAt_add hK hKne hK' hK'ne (π / 2 - θ)).ae_notMem volume,
    (countable_excAt_add hK hKne hK' hK'ne (π / 2)).ae_notMem volume] with t h1 h2 _
  have d1 : deriv (fun t => dS K K' (al θ t)) t = dE K K' (al θ t) :=
    deriv_dS_add hK hKne hK' hK'ne h1
  have d2 : deriv (fun t => dS K K' (be t)) t = dE K K' (be t) :=
    deriv_dS_add hK hKne hK' hK'ne h2
  rw [cross_dq_dD hs.ne', Sq.W, d1, d2]

/-! ## Proposition 9.6.1 in polarized form, and Theorem 9.6.2 -/

/-- The wall equality at the cut of `B` gives `ϖ(φ) = −x(φ)` (end condition (9.3)). -/
theorem triples_dS_B (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    dS B B' (al θ φ + π) = -dS K K' (al θ φ) := by
  have h1 := hP.wallB_left
  have h2 := hP'.wallB_left
  unfold dS; linarith

/-- The wall equality at the cut of `D` gives `ϱ(χ) = −y(χ)` (end condition (9.3)). -/
theorem triples_dS_D (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    dS D D' (be (θ - φ) + π) = -dS K K' (be (θ - φ)) := by
  have h1 := hP.wallD_right
  have h2 := hP'.wallD_right
  unfold dS; linarith

/-- **Proposition 9.6.1** (polarized): the negative second variation of `Q_θ` along the segment
from `P` to `P*` is the quadratic expression of the proof of Theorem 9.6.2 in the support
differences `x = δh_K ∘ α`, `y = δh_K ∘ β`, `ϖ = δh_B ∘ (α + π)`, `ϱ = δh_D ∘ (β + π)`. -/
theorem two_mul_Qmix_sub (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    2 * (Qmix θ φ K B D K' B' D' - Qθ θ φ K B D - Qθ θ φ K' B' D') =
      Sq.sosS θ φ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
        (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π)) := by
  have hpi := pi_pos
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hKcap := hP.injCap.isCap
  have hK'cap := hP'.injCap.isCap
  have v1 := volumeReal_eq_volB hKcap.isCompact hKcap.convex hKcap.nonempty
  have v2 := volumeReal_eq_volB hK'cap.isCompact hK'cap.convex hK'cap.nonempty
  simp only [measureReal_def] at v1 v2
  have p1 := volB_polar hθ0 hθ1 hKcap hK'cap
  have p2 := tailD_polar hφ0 hφθ hP hP'
  have p3 := segD_polar (K := K) (K' := K') hs.ne' (triples_dS_D hP hP')
  have p4 := core_polar_W hs hKcap.isCompact hKcap.nonempty hK'cap.isCompact hK'cap.nonempty φ
    (θ - φ)
  have p5 := segB_polar (K := K) (K' := K') hs.ne' (triples_dS_B hP hP')
  have p6 := tailB_polar hφ0 hφθ hP hP'
  unfold Qmix Qθ Sq.sosS
  simp only [arcJ_eq_convJ, ← convB_self]
  beta_reduce
  linarith

/-- The support differences of two triples are Lipschitz and satisfy the end conditions (9.3). -/
theorem triples_sosS_nonneg (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ / 2)
    (hP : InTriples θ φ K B D) (hP' : InTriples θ φ K' B' D') :
    0 ≤ Sq.sosS θ φ (fun t => dS K K' (al θ t)) (fun t => dS K K' (be t))
        (fun t => dS B B' (al θ t + π)) (fun t => dS D D' (be t + π)) := by
  have hKcap := hP.injCap.isCap
  have hK'cap := hP'.injCap.isCap
  obtain ⟨Lx, hx⟩ := lipschitz_dS_add hKcap.isCompact hKcap.nonempty hK'cap.isCompact
    hK'cap.nonempty (π / 2 - θ)
  obtain ⟨Ly, hy⟩ := lipschitz_dS_add hKcap.isCompact hKcap.nonempty hK'cap.isCompact
    hK'cap.nonempty (π / 2)
  obtain ⟨Lp, hp⟩ := lipschitz_dS_add hP.body_B.isCompact hP.body_B.nonempty
    hP'.body_B.isCompact hP'.body_B.nonempty (π / 2 - θ + π)
  obtain ⟨Lr, hr⟩ := lipschitz_dS_add hP.body_D.isCompact hP.body_D.nonempty
    hP'.body_D.isCompact hP'.body_D.nonempty (π / 2 + π)
  have ep : (fun t => dS B B' (t + (π / 2 - θ + π))) = fun t => dS B B' (al θ t + π) :=
    funext fun t => by simp only [al]; ring_nf
  have er : (fun t => dS D D' (t + (π / 2 + π))) = fun t => dS D D' (be t + π) :=
    funext fun t => by simp only [be]; ring_nf
  rw [ep] at hp
  rw [er] at hr
  refine Sq.sosS_nonneg θ φ _ _ _ _ hθ0 hθ1 hφ0 hφθ hx hy hp hr ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [al_self, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [be_zero, dS, hKcap.supp_top, hK'cap.supp_top, sub_self]
  · simp only [al_self, show π / 2 + π = 3 * π / 2 by ring, dS, triples_B_floor hP,
      triples_B_floor hP', sub_self]
  · exact triples_dS_B hP hP'
  · simp only [be_zero, show π / 2 + π = 3 * π / 2 by ring, dS, triples_D_floor hP,
      triples_D_floor hP', sub_self]
  · exact triples_dS_D hP hP'

/-- **Theorem 9.6.2** (`Thm962Nonneg`): on `L_θ`, `Q_θ(P) + Q_θ(P*) ≤ M(P, P*)`. -/
theorem thm962Nonneg : Thm962Nonneg := by
  intro θ φ K B D K' B' D' hθ0 hθ1 hφ0 hφθ hP hP'
  have h1 := two_mul_Qmix_sub hθ0 hθ1 hφ0 hφθ hP hP'
  have h2 := triples_sosS_nonneg hθ0 hθ1 hφ0 hφθ hP hP'
  linarith

/-- **Theorem 9.6.4** (concavity of `Q_θ` on `L_θ`). -/
theorem thm964Concave : Thm964Concave := thm964Concave_of_thm962Nonneg thm962Nonneg

/-- **Theorem 9.6.4 with Proposition 9.6.5** (`Acute.Thm964Prop965`). -/
theorem thm964Prop965 : Thm964Prop965 := thm964Prop965_of_thm962Nonneg thm962Nonneg

end AngledSofa.Acute.Conc96
