import SofaProof.Paper.Ch18_P1851e
import SofaProof.Obtuse.PartialII.Deriv
import SofaProof.Obtuse.PartialII.Stationary
import SofaProof.Teardrop.Shape

/-!
# Proposition 18.5.1(g), and Proposition 18.5.1 as printed

**Proposition 18.5.1(g)**: "At `ε = 0` the amplitude reduces to that of Definition 14.1.2,
`ℓ₀ = ½ ℓ` and `Q*_II(θ, 0) = T(θ)`. The function `Q*_II(θ, ·)` is smooth on `[0, γ)`."

Here `θ ∈ (π/2, π)` (the standing range of Proposition 18.5.1) and `γ = π − θ`.

* `mII_eps_zero`: the amplitude `m` of Section 18.5 at `ε = 0` is the amplitude `m` of
  Definition 14.1.2 (`Teardrop.m`). With it, `ϰ = γ̄ = γ`, `X_ϰ = X`, `Φ_± = cos X ± χ sin X`
  (`XkII_eps_zero`, `gbarII_eps_zero`, `PhiPlusII_eps_zero`, `PhiMinusII_eps_zero`), and the
  stationary radii are those of the teardrop (`rhoAK_eps_zero`, `rhoCK_eps_zero`), as in the
  printed proof.
* `ellII_eps_zero`: `ℓ₀ = ½ ℓ`, with `ℓ = s ϱ_A(0)` the common length of the two horizontal edges of
  the teardrop (Lemma 14.2.3, `Teardrop.edgeLength`); `ellII_eps_zero_edge` gives the same with
  `ℓ` read off the teardrop as `A(γ)₁ − q(0)₁`.
* `QstarII_zero` (existing, `Obtuse/PartialII/Result.lean`): `Q*_II(θ, 0) = T(θ)`.
* `contDiffAt_QstarII`: `Q*_II(θ, ·)` is `C^n` for every `n` (including `n = ∞` and `n = ω`)
  at every point of `[0, γ)`, i.e. on an open neighborhood of each point (two-sided at `ε = 0`);
  `contDiffOn_QstarII`: hence `ContDiffOn ℝ ∞ (Q*_II(θ, ·)) [0, γ)`.
* `prop1851g`: the four clauses of (g) together.
* `prop1851`: **Proposition 18.5.1 (a)–(g)** together, for `0 < ε < γ`, collecting
  `hasDerivAt_rhoAK`, `hasDerivAt_rhoCK` (a), `P1851.prop1851b` (b), `P1851.prop1851c` (c),
  `P1851.prop1851d` (d), `P1851e.prop1851e` (e), `P1851e.q_stat` with `QstarII_eq_integral` (f)
  and `prop1851g` (g).
-/

noncomputable section

namespace AngledSofa.Obtuse.P1851G

open Real Set Sofa MeasureTheory AngledSofa.Acute intervalIntegral
open AngledSofa.Obtuse AngledSofa.Obtuse.PartialQ AngledSofa.Obtuse.Attain
open AngledSofa.Obtuse.P1851 AngledSofa.Obtuse.P1851e AngledSofa.Obtuse.Concavity
open AngledSofa.Paper.L184
open scoped RealInnerProductSpace ContDiff

variable {θ : ℝ}

/-! ## The data at `ε = 0` -/

/-- At `ε = 0`, `X_ϰ = ν γ / 2 = X` (Definition 14.1.2). -/
theorem XkII_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) : XkII θ 0 = Teardrop.X θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  rw [XkII, ← h.ν_mul_half_gamma]; ring

/-- At `ε = 0`, `γ̄ = γ`. -/
theorem gbarII_eps_zero : gbarII θ 0 = π - θ := by rw [gbarII]; ring

/-- At `ε = 0`, `Φ₊ = cos X + χ sin X` (Definition 14.1.2). -/
theorem PhiPlusII_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) :
    PhiPlusII θ 0 = cos (Teardrop.X θ) + Teardrop.χ θ * sin (Teardrop.X θ) := by
  rw [PhiPlusII, XkII_eps_zero h0 h1]

/-- At `ε = 0`, `Φ₋ = cos X − χ sin X` (Definition 14.1.2). -/
theorem PhiMinusII_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) :
    PhiMinusII θ 0 = cos (Teardrop.X θ) - Teardrop.χ θ * sin (Teardrop.X θ) := by
  rw [PhiMinusII, XkII_eps_zero h0 h1]

/-- **Proposition 18.5.1(g)**, first clause: at `ε = 0` the amplitude
`m = 3 r₀ cos γ̄ / (s χ N₂)` of Section 18.5 reduces to the amplitude
`m = −3c / (2 (2 + c) s² Φ₊)` of Definition 14.1.2. -/
theorem mII_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) : mII θ 0 = Teardrop.m θ := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hX := XkII_eps_zero h0 h1
  have hs := h.sin_pos
  have hΦ := h.Φ_pos
  have h2 := Teardrop.two_add_cos_pos θ
  rw [mII, chiN2II, PhiPlusII, PhiMinusII, gbarII, hX, Teardrop.m]
  simp only [sub_zero, zero_div, sin_zero, mul_zero, add_zero, cos_pi_sub, sin_pi_sub]
  field_simp

/-- At `ε = 0` the stationary radius `ϱ_A` of Section 18.5 is the radius `ϱ_A` of the teardrop
(Definition 14.1.2), as in the proof of Proposition 18.5.1(g). -/
theorem rhoAK_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) : rhoAK θ 0 = Teardrop.ρA θ := by
  funext t
  rw [rhoAK, mII_eps_zero h0 h1, phiII, Teardrop.ρA, sub_zero]

/-- At `ε = 0` the stationary radius `ϱ_C` of Section 18.5 is the radius `ϱ_C` of the teardrop. -/
theorem rhoCK_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) : rhoCK θ 0 = Teardrop.ρC θ := by
  funext t
  rw [rhoCK, rhoAK_eps_zero h0 h1, Teardrop.ρC, sub_zero]

/-- At `ε = 0`, `ϱ_A(0) = r₀ + m Φ₋` is the end radius `ϱ_A(0)` of the teardrop. -/
theorem rhoA0II_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) : rhoA0II θ 0 = Teardrop.ρA θ 0 := by
  rw [← rhoAK_zero, rhoAK_eps_zero h0 h1]

/-- **Proposition 18.5.1(g)**, second clause: `ℓ₀ = ½ ℓ`, where `ℓ = s ϱ_A(0)` is the common
length of the two horizontal edges of the teardrop (Lemma 14.2.3). -/
theorem ellII_eps_zero (h0 : π / 2 < θ) (h1 : θ < π) :
    ellII θ 0 = Teardrop.edgeLength θ / 2 := by
  rw [ellII, rhoA0II_eps_zero h0 h1, Teardrop.edgeLength]
  simp

/-- `ℓ₀ = ½ ℓ` with `ℓ = A(γ)₁ − q(0)₁` the length of the upper horizontal edge `[q(0), A(γ)]` of
the teardrop (Lemma 14.2.3). -/
theorem ellII_eps_zero_edge (h0 : π / 2 < θ) (h1 : θ < π) :
    ellII θ 0 = (Teardrop.A θ (π - θ) 0 - Teardrop.q θ 0 0) / 2 := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  rw [ellII_eps_zero h0 h1, Teardrop.edgeLength, h.edge_length.1]

/-! ## Smoothness on `[0, γ)` -/

/-- **Proposition 18.5.1(g)**, smoothness: for `0 ≤ ε < γ`, `Q*_II(θ, ·)` is `C^n` near `ε`, for
every `n : WithTop ℕ∞` (in particular `n = ∞`; also `n = ω`). As in the printed proof, the only
denominator that could vanish is `χ N₂`, and `χ N₂ > 0` on `[0, γ)` (`chiN2II_pos`); the other
denominators are `2 + c`, `s`, `ν` and `cos(ε/2)`. At `ε = 0` this is two-sided. -/
theorem contDiffAt_QstarII {n : WithTop ℕ∞} (h0 : π / 2 < θ) (h1 : θ < π) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < π - θ) : ContDiffAt ℝ n (QstarII θ) ε := by
  have h : Teardrop.Angle θ := ⟨h0.le, h1⟩
  have hpi := pi_pos
  have hs0 : sin θ ≠ 0 := h.sin_pos.ne'
  have hν0 : Teardrop.ν θ ≠ 0 := h.ν_pos.ne'
  have hct : cos (ε / 2) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hN0 : chiN2II θ ε ≠ 0 := (chiN2II_pos h0 h1 hε0 hε1).ne'
  have hX : ContDiff ℝ n (XkII θ) := by unfold XkII; fun_prop
  have hPp : ContDiff ℝ n (PhiPlusII θ) := by unfold PhiPlusII; fun_prop
  have hPm : ContDiff ℝ n (PhiMinusII θ) := by unfold PhiMinusII; fun_prop
  have hg : ContDiff ℝ n (gbarII θ) := by unfold gbarII; fun_prop
  have hN : ContDiff ℝ n (chiN2II θ) := by unfold chiN2II; fun_prop
  have hm : ContDiffAt ℝ n (mII θ) ε := by
    have e : mII θ = fun e => 3 * (1 / (2 + cos θ)) * cos (gbarII θ e) / (sin θ * chiN2II θ e) :=
      rfl
    rw [e]
    exact ContDiffAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hs0 hN0)
  have hd : ContDiffAt ℝ n (fun e : ℝ => e / 2) ε := by fun_prop
  have htan : ContDiffAt ℝ n (fun e : ℝ => tan (e / 2)) ε :=
    ContDiffAt.comp (g := Real.tan) (f := fun e : ℝ => e / 2) ε
      (Real.contDiffAt_tan.2 hct) hd
  have e : QstarII θ = fun e => (π - θ - e) / (2 + cos θ) +
      2 * mII θ e / Teardrop.ν θ * sin (XkII θ e) +
      (tan (e / 2) + sin θ * (1 / (2 + cos θ) + mII θ e * PhiMinusII θ e)) / 2 := rfl
  rw [e]
  have hXa : ContDiffAt ℝ n (XkII θ) ε := hX.contDiffAt
  have hPma : ContDiffAt ℝ n (PhiMinusII θ) ε := hPm.contDiffAt
  fun_prop

/-- **Proposition 18.5.1(g)**, smoothness: `Q*_II(θ, ·)` is smooth (`C^∞`) on `[0, γ)`. -/
theorem contDiffOn_QstarII (h0 : π / 2 < θ) (h1 : θ < π) :
    ContDiffOn ℝ ∞ (QstarII θ) (Ico 0 (π - θ)) := fun _ hε =>
  (contDiffAt_QstarII h0 h1 hε.1 hε.2).contDiffWithinAt

/-! ## Proposition 18.5.1(g) -/

/-- **Proposition 18.5.1(g)** (`θ ∈ (π/2, π)`): at `ε = 0` the amplitude reduces to that of
Definition 14.1.2 (`m = Teardrop.m`, and then the radii are those of the teardrop), `ℓ₀ = ½ ℓ`
(`ℓ = s ϱ_A(0)`, Lemma 14.2.3) and `Q*_II(θ, 0) = T(θ)`. The function `Q*_II(θ, ·)` is smooth on
`[0, γ)`: `C^∞` at every point of `[0, γ)` (two-sided at `0`), hence `ContDiffOn ℝ ∞` on
`[0, γ)`. -/
theorem prop1851g (h0 : π / 2 < θ) (h1 : θ < π) :
    mII θ 0 = Teardrop.m θ ∧ rhoAK θ 0 = Teardrop.ρA θ ∧ rhoCK θ 0 = Teardrop.ρC θ ∧
      ellII θ 0 = Teardrop.edgeLength θ / 2 ∧ QstarII θ 0 = Tarea θ ∧
      (∀ ε ∈ Ico 0 (π - θ), ContDiffAt ℝ ∞ (QstarII θ) ε) ∧
      ContDiffOn ℝ ∞ (QstarII θ) (Ico 0 (π - θ)) :=
  ⟨mII_eps_zero h0 h1, rhoAK_eps_zero h0 h1, rhoCK_eps_zero h0 h1, ellII_eps_zero h0 h1,
    QstarII_zero h0 h1, fun _ hε => contDiffAt_QstarII h0 h1 hε.1 hε.2, contDiffOn_QstarII h0 h1⟩

/-! ## Proposition 18.5.1, (a)–(g) together -/

/-- **Proposition 18.5.1** (The stationary data), all seven parts, for `θ ∈ (π/2, π)` and
`0 < ε < γ` (`Std θ ε`), `ϰ = γ − ε`:
* (a) `s ϱ_A′ = 2ϱ_C + cϱ_A − 1` and `s ϱ_C′ = −2ϱ_A − cϱ_C + 1` (the radii are differentiable);
* (b) closure (`P1851.prop1851b`);
* (c) the contact relations on `[0, ϰ]` (`P1851.prop1851c`, which holds at every `t`);
* (d) `d* ∈ H₁^ϰ` and its contacts, radii, tip, inner corner, `F`, `G` (`P1851.prop1851d`);
* (e) `DQ_ϰ(d*)[L] = 0` for every `L ∈ H₀^ϰ` (`P1851e.prop1851e`, for the extension `EK` of
  Lemma 18.4.1 with Lipschitz `L` and for `Q_ϰ = J(Γ_d)` (`QdK`) with `C²` `L`);
* (f) `Q_ϰ(d*) = ½ ∫₀^ϰ (ϱ_A + ϱ_C) dt + ℓ_ε = Q*_II(θ, ε)`, for both `QdK` and `EK`;
* (g) `prop1851g` (a statement about `ε = 0`, depending only on `θ`). -/
theorem prop1851 {ε : ℝ} (h : Std θ ε) :
    -- (a)
    (Differentiable ℝ (rhoAK θ ε) ∧ Differentiable ℝ (rhoCK θ ε) ∧
      ∀ t, sin θ * deriv (rhoAK θ ε) t = 2 * rhoCK θ ε t + cos θ * rhoAK θ ε t - 1 ∧
        sin θ * deriv (rhoCK θ ε) t = -2 * rhoAK θ ε t - cos θ * rhoCK θ ε t + 1) ∧
    -- (b)
    (curveA θ ε (kap θ ε) = Pplus - ellII θ ε • vE ε ∧
      curveQ θ ε (kap θ ε) = Pminus ε + ellII θ ε • vE ε ∧
      dist (curveQ θ ε 0) Pplus = ellII θ ε ∧ dist (curveA θ ε (kap θ ε)) Pplus = ellII θ ε ∧
      dist (Pminus ε) (curveC θ ε 0) = ellII θ ε ∧
      dist (curveQ θ ε (kap θ ε)) (Pminus ε) = ellII θ ε) ∧
    -- (c)
    (∀ t ∈ Icc 0 (kap θ ε),
      ⟪curveA θ ε t - curveQ θ ε t, e1 θ t⟫ = 1 ∧
      ⟪curveA θ ε t - curveQ θ ε t, v1 θ t⟫ = -(sin θ * rhoCK θ ε t) ∧
      ⟪curveC θ ε t - curveQ θ ε t, e2 t⟫ = 1 ∧
      ⟪curveC θ ε t - curveQ θ ε t, v2 t⟫ = sin θ * rhoAK θ ε t) ∧
    -- (d)
    (ContDiff ℝ 2 (aS θ ε) ∧ ContDiff ℝ 2 (bS θ ε) ∧
      aS θ ε (kap θ ε) = 1 / 2 * cos ε ∧ bS θ ε 0 = 1 / 2 ∧
      Tip.AH θ (aS θ ε) = curveA θ ε ∧ Tip.CH (bS θ ε) = curveC θ ε ∧
      (∀ t, aS θ ε t + deriv (deriv (aS θ ε)) t = rhoAK θ ε t) ∧
      (∀ t, bS θ ε t + deriv (deriv (bS θ ε)) t = rhoCK θ ε t) ∧
      curveC θ ε (kap θ ε) = curveA θ ε 0 ∧
      (∀ z : ℝ², (⟪z, e1 θ 0⟫ = aS θ ε 0 ∧ ⟪z, e2 (kap θ ε)⟫ = bS θ ε (kap θ ε)) ↔
        z = curveA θ ε 0) ∧
      (∀ t, Tip.yH θ (aS θ ε) (bS θ ε) t - wII θ t = curveQ θ ε t) ∧
      (∀ t, Tip.fH θ (aS θ ε) (bS θ ε) t - sin θ / (1 + cos θ) = -(sin θ * rhoCK θ ε t) ∧
        Tip.gH θ (aS θ ε) (bS θ ε) t - sin θ / (1 + cos θ) = -(sin θ * rhoAK θ ε t))) ∧
    -- (e)
    ((∀ La Lb : ℝ → ℝ, LipI (π - θ - ε) La → LipI (π - θ - ε) Lb → La (π - θ - ε) = 0 →
      Lb 0 = 0 →
      (∀ s : ℝ, EK θ (π - θ - ε) (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
        QstarII θ ε + s ^ 2 * PsiK θ ε (yL1 θ La Lb) (yL2 θ La Lb)) ∧
      HasDerivAt (fun s => EK θ (π - θ - ε) (fun t => aS θ ε t + s * La t)
        (fun t => bS θ ε t + s * Lb t)) 0 0) ∧
    (∀ La Lb : ℝ → ℝ, ContDiff ℝ 2 La → ContDiff ℝ 2 Lb → La (π - θ - ε) = 0 → Lb 0 = 0 →
      (∀ s : ℝ, QdK θ ε (fun t => aS θ ε t + s * La t) (fun t => bS θ ε t + s * Lb t) =
        QstarII θ ε + s ^ 2 * PsiK θ ε (yL1 θ La Lb) (yL2 θ La Lb)) ∧
      HasDerivAt (fun s => QdK θ ε (fun t => aS θ ε t + s * La t)
        (fun t => bS θ ε t + s * Lb t)) 0 0)) ∧
    -- (f)
    (QdK θ ε (aS θ ε) (bS θ ε) =
        1 / 2 * (∫ t in (0 : ℝ)..(π - θ - ε), (rhoAK θ ε t + rhoCK θ ε t)) + ellII θ ε ∧
      EK θ (π - θ - ε) (aS θ ε) (bS θ ε) =
        1 / 2 * (∫ t in (0 : ℝ)..(π - θ - ε), (rhoAK θ ε t + rhoCK θ ε t)) + ellII θ ε ∧
      1 / 2 * (∫ t in (0 : ℝ)..(π - θ - ε), (rhoAK θ ε t + rhoCK θ ε t)) + ellII θ ε =
        QstarII θ ε) ∧
    -- (g)
    (mII θ 0 = Teardrop.m θ ∧ rhoAK θ 0 = Teardrop.ρA θ ∧ rhoCK θ 0 = Teardrop.ρC θ ∧
      ellII θ 0 = Teardrop.edgeLength θ / 2 ∧ QstarII θ 0 = Tarea θ ∧
      (∀ ε ∈ Ico 0 (π - θ), ContDiffAt ℝ ∞ (QstarII θ) ε) ∧
      ContDiffOn ℝ ∞ (QstarII θ) (Ico 0 (π - θ))) := by
  have hA := h.angle
  have hs0 : sin θ ≠ 0 := hA.sin_pos.ne'
  have hI := (QstarII_eq_integral ε hA).symm
  have hst := q_stat h
  have he := prop1851e h
  refine ⟨⟨fun t => (hasDerivAt_rhoAK ε hA t).differentiableAt,
      fun t => (hasDerivAt_rhoCK ε hA t).differentiableAt, fun t => ⟨?_, ?_⟩⟩,
    prop1851b h, fun t _ => prop1851c h t, prop1851d h, ⟨he.1, he.2.1⟩,
    ⟨by rw [hst.2, hI], by rw [hst.1, hI], hI⟩, prop1851g h.h0 h.h1⟩
  · rw [(hasDerivAt_rhoAK ε hA t).deriv]; field_simp
  · rw [(hasDerivAt_rhoCK ε hA t).deriv]; field_simp

end AngledSofa.Obtuse.P1851G
