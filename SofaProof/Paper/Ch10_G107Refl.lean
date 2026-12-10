import SofaProof.Paper.Ch10_G107Bal
import SofaProof.Paper.Ch19_T1962
import SofaProof.Paper.Ch08_T845

/-!
# Lemma 10.7.5: Reflection; and translations

**Lemma 10.7.5 (Reflection), Section 10.7.** Let `q` be `C¹` on `[0, θ]` and `C²` off
a finite set, and let `𝓡` be the reflection in the vertical line through `q(θ/2)`. The reflected
path `q̃(t) = 𝓡 q(θ − t)` has arms `f̃(t) = g(θ − t)` and `g̃(t) = f(θ − t)`, radii
`ρ̃_α(t) = ρ_β(θ − t)` and `ρ̃_β(t) = ρ_α(θ − t)`, and curves `c̃_α(t) = 𝓡 c_β(θ − t)` and
`Ẽ_B(t) = 𝓡 E_D(θ − t)`. Hence:
(a) `q(θ − t) = 𝓡 q(t)` for all `t` if and only if `g(t) = f(θ − t)` for all `t`;
(b) in that case `E_B(θ − t) = 𝓡 E_D(t)` and `c_α(θ − t) = 𝓡 c_β(t)`;
(c) `q` satisfies (g:ode) with phase `(δ_D, δ_B; δ_q)` near `θ − t` if and only if `q̃`
satisfies it with phase `(δ_B, δ_D; δ_q)` near `t`.

**Translations** (Section 10.7). For a constant vector `e`, the path `q + e` has the
same arms and radii as `q`. Its curves `c_α, c_β, E_B, E_D`, its reflection `𝓡` and its set
`S(q + e) = S(q) + e` are translated by `e`. A horizontal translation also preserves `P` and the
cap conditions, so a translate of the corner path of a cap is the corner path of the translated
cap.

## Conventions

* The domain of the path is `D = [0, θ]` and `0 < θ < π`. The arm and curve identities hold at
  every `t ∈ [0, θ]` where `q` is differentiable within `[0, θ]` at `θ − t` (in particular
  everywhere if `q` is `C¹` on `[0, θ]`); the radius identities hold at every `t ∈ (0, θ)` where
  the velocity is differentiable at `θ − t` (off the finite set).
* (a) and (b) need only `q ∈ C¹[0, θ]`. In (c), "near `θ − t`" is an arbitrary open interval
  `(θ − b, θ − a)` and "near `t`" is `(a, b)`; (c) holds for any path.
* Translations: the set identity `S(q + e) = S(q) + e` is proved for horizontal `e` (`e_y = 0`),
  which is the case used (`e = (τ, 0)`): the strip `P` in the definition of `S(q)` is fixed, so for
  `e_y ≠ 0` the identity fails in general. All other translation statements hold for every `e`.

## Main statements

* `arms_reflPath`, `bigFG_reflPath`, `radii_reflPath`, `contacts_reflPath`, `tails_reflPath`:
  the arms, radii and curves of `q̃` (`reflPath`).
* `lemma_10_7_5a`, `lemma_10_7_5b`, `lemma_10_7_5c`: (a)–(c); `lemma_10_7_5`: the lemma
  collected under the printed hypotheses.
* `translate_arms`, `translate_curves`, `translate_wedge`, `translate_sofa`, `translate_cap`:
  the paragraph "Translations".
-/

noncomputable section

namespace AngledSofa.Paper.G107

open Real Set Sofa AngledSofa.Acute Filter Topology
open scoped RealInnerProductSpace

variable {θ : ℝ}

/-! ## The reflection `Λ = diag(−1, 1)` and `𝓡` -/

/-- `Λ` as a continuous linear map. -/
def flipXL : ℝ² →L[ℝ] ℝ² :=
  LinearMap.toContinuousLinearMap
    { toFun := flipX
      map_add' := fun x y => by ext i; fin_cases i <;> simp [flipX]; ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [flipX] }

@[simp] theorem flipXL_apply (p : ℝ²) : flipXL p = flipX p := rfl

theorem flipX_add (p p' : ℝ²) : flipX (p + p') = flipX p + flipX p' := flipXL.map_add p p'
theorem flipX_sub (p p' : ℝ²) : flipX (p - p') = flipX p - flipX p' := flipXL.map_sub p p'
theorem flipX_neg (p : ℝ²) : flipX (-p) = -flipX p := flipXL.map_neg p
theorem flipX_smul (r : ℝ) (p : ℝ²) : flipX (r • p) = r • flipX p := flipXL.map_smul r p

@[simp] theorem flipX_flipX (p : ℝ²) : flipX (flipX p) = p := by
  ext i; fin_cases i <;> simp [flipX]

theorem inner_flipX_flipX (p p' : ℝ²) : ⟪flipX p, flipX p'⟫ = ⟪p, p'⟫ := by
  rw [inner_eq, inner_eq]; simp

theorem inner_flipX_left (p x : ℝ²) : ⟪flipX p, x⟫ = ⟪p, flipX x⟫ := by
  rw [inner_eq, inner_eq]; simp

/-- `Λ u_α(t) = u_β(θ − t)`. -/
theorem flipX_u_al (θ t : ℝ) : flipX (u (al θ t)) = u (be (θ - t)) := by
  ext i; fin_cases i <;> simp [flipX]

/-- `Λ v_α(t) = −v_β(θ − t)`. -/
theorem flipX_v_al (θ t : ℝ) : flipX (v (al θ t)) = -v (be (θ - t)) := by
  ext i; fin_cases i <;> simp [flipX]

/-- `Λ u_β(t) = u_α(θ − t)`. -/
theorem flipX_u_be (θ t : ℝ) : flipX (u (be t)) = u (al θ (θ - t)) := by
  ext i; fin_cases i <;> simp [flipX]

/-- `Λ v_β(t) = −v_α(θ − t)`. -/
theorem flipX_v_be (θ t : ℝ) : flipX (v (be t)) = -v (al θ (θ - t)) := by
  ext i; fin_cases i <;> simp [flipX]

theorem mirrorR_eq (θ : ℝ) (q : ℝ → ℝ²) (z : ℝ²) :
    mirrorR θ q z = flipX z + !₂[2 * q (θ / 2) 0, 0] := by
  ext i; fin_cases i <;> simp [mirrorR, flipX]; ring

theorem mirrorR_add (θ : ℝ) (q : ℝ → ℝ²) (z w : ℝ²) :
    mirrorR θ q (z + w) = mirrorR θ q z + flipX w := by
  rw [mirrorR_eq, mirrorR_eq, flipX_add]; abel

theorem mirrorR_sub (θ : ℝ) (q : ℝ → ℝ²) (z w : ℝ²) :
    mirrorR θ q (z - w) = mirrorR θ q z - flipX w := by
  rw [mirrorR_eq, mirrorR_eq, flipX_sub]; abel

@[simp] theorem mirrorR_mirrorR (θ : ℝ) (q : ℝ → ℝ²) (z : ℝ²) :
    mirrorR θ q (mirrorR θ q z) = z := by
  ext i; fin_cases i <;> simp [mirrorR]

/-- `𝓡` fixes `q(θ/2)`. -/
theorem mirrorR_self (θ : ℝ) (q : ℝ → ℝ²) : mirrorR θ q (q (θ / 2)) = q (θ / 2) := by
  ext i; fin_cases i <;> simp [mirrorR]; ring

theorem reflPath_half (θ : ℝ) (q : ℝ → ℝ²) : reflPath θ q (θ / 2) = q (θ / 2) := by
  rw [reflPath, show θ - θ / 2 = θ / 2 by ring, mirrorR_self]

/-- The reflected path has the same reflection `𝓡`. -/
theorem mirrorR_reflPath (θ : ℝ) (q : ℝ → ℝ²) : mirrorR θ (reflPath θ q) = mirrorR θ q := by
  funext z; simp only [mirrorR, reflPath_half]

/-- `q̃̃ = q`. -/
theorem reflPath_reflPath (θ : ℝ) (q : ℝ → ℝ²) : reflPath θ (reflPath θ q) = q := by
  funext t; simp only [reflPath, mirrorR_reflPath, sub_sub_cancel, mirrorR_mirrorR]

theorem reflPath_eq (θ : ℝ) (q : ℝ → ℝ²) :
    reflPath θ q = fun t => flipXL (q (θ - t)) + !₂[2 * q (θ / 2) 0, 0] := by
  funext t; rw [reflPath, mirrorR_eq, flipXL_apply]

/-! ## Velocity, arms, radii and curves of the reflected path -/

theorem mapsTo_const_sub_Icc (θ : ℝ) : MapsTo (fun s => θ - s) (Icc 0 θ) (Icc 0 θ) :=
  fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- `q̃'(t) = −Λ q'(θ − t)`, within `[0, θ]`. -/
theorem hasDerivWithinAt_reflPath {q : ℝ → ℝ²} {p : ℝ²} {t : ℝ}
    (hq : HasDerivWithinAt q p (Icc 0 θ) (θ - t)) :
    HasDerivWithinAt (reflPath θ q) (-flipX p) (Icc 0 θ) t := by
  have hσ : HasDerivWithinAt (fun s => θ - s) (-1) (Icc 0 θ) t :=
    ((hasDerivAt_id t).const_sub θ).hasDerivWithinAt
  have H := (flipXL.hasFDerivAt.comp_hasDerivWithinAt t
    (hq.scomp t hσ (mapsTo_const_sub_Icc θ))).add_const (!₂[2 * q (θ / 2) 0, 0])
  rw [reflPath_eq]
  refine H.congr_deriv ?_
  simp [flipX_neg]

theorem derivWithin_reflPath (h0 : 0 < θ) {q : ℝ → ℝ²} {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hq : DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - t)) :
    derivWithin (reflPath θ q) (Icc 0 θ) t = -flipX (derivWithin q (Icc 0 θ) (θ - t)) :=
  (hasDerivWithinAt_reflPath hq.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc h0 t ht)

/-- **Lemma 10.7.5**: `f̃(t) = g(θ − t)` and `g̃(t) = f(θ − t)`. -/
theorem arms_reflPath (h0 : 0 < θ) {q : ℝ → ℝ²} {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hq : DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - t)) :
    armF θ (Icc 0 θ) (reflPath θ q) t = armG θ (Icc 0 θ) q (θ - t) ∧
      armG θ (Icc 0 θ) (reflPath θ q) t = armF θ (Icc 0 θ) q (θ - t) := by
  rw [armF, armG, armF, armG, derivWithin_reflPath h0 ht hq, inner_neg_left, inner_neg_left,
    inner_flipX_left, inner_flipX_left, flipX_u_al, flipX_u_be]
  constructor <;> ring

/-- `F̃(t) = G(θ − t)` and `G̃(t) = F(θ − t)`. -/
theorem bigFG_reflPath (h0 : 0 < θ) {q : ℝ → ℝ²} {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hq : DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - t)) :
    bigF θ (Icc 0 θ) (reflPath θ q) t = bigG θ (Icc 0 θ) q (θ - t) ∧
      bigG θ (Icc 0 θ) (reflPath θ q) t = bigF θ (Icc 0 θ) q (θ - t) := by
  obtain ⟨h1, h2⟩ := arms_reflPath h0 ht hq
  exact ⟨by rw [bigF, bigG, h1], by rw [bigF, bigG, h2]⟩

/-- **Lemma 10.7.5**: `ρ̃_α(t) = ρ_β(θ − t)` and `ρ̃_β(t) = ρ_α(θ − t)`, for a `C¹`
path at a time `t ∈ (0, θ)` where the velocity is differentiable at `θ − t`. -/
theorem radii_reflPath (h0 : 0 < θ) {q : ℝ → ℝ²} (hq : ContDiffOn ℝ 1 q (Icc 0 θ)) {t : ℝ}
    (ht : t ∈ Ioo 0 θ) (h2 : DifferentiableAt ℝ (derivWithin q (Icc 0 θ)) (θ - t)) :
    rhoAl θ (Icc 0 θ) (reflPath θ q) t = rhoBe θ (Icc 0 θ) q (θ - t) ∧
      rhoBe θ (Icc 0 θ) (reflPath θ q) t = rhoAl θ (Icc 0 θ) q (θ - t) := by
  have hdiff : ∀ s ∈ Icc 0 θ, DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - s) := fun s hs =>
    (hq.differentiableOn one_ne_zero) _ (mapsTo_const_sub_Icc θ hs)
  have heq : derivWithin (reflPath θ q) (Icc 0 θ) =ᶠ[𝓝 t]
      fun s => -flipXL (derivWithin q (Icc 0 θ) (θ - s)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [derivWithin_reflPath h0 hs (hdiff s hs), flipXL_apply]
  have hd : HasDerivAt (fun s => -flipXL (derivWithin q (Icc 0 θ) (θ - s)))
      (-flipXL (-deriv (derivWithin q (Icc 0 θ)) (θ - t))) t :=
    (flipXL.hasFDerivAt.comp_hasDerivAt t (h2.hasDerivAt.comp_const_sub θ t)).neg
  have h2d : deriv (derivWithin (reflPath θ q) (Icc 0 θ)) t =
      flipX (deriv (derivWithin q (Icc 0 θ)) (θ - t)) := by
    rw [heq.deriv_eq, hd.deriv, map_neg, neg_neg, flipXL_apply]
  have h1d := derivWithin_reflPath h0 (Ioo_subset_Icc_self ht) (hdiff t (Ioo_subset_Icc_self ht))
  rw [rhoAl, rhoBe, rhoAl, rhoBe, h2d, h1d, inner_neg_right, inner_neg_right,
    ← flipX_flipX (u (al θ t)), ← flipX_flipX (v (al θ t)), ← flipX_flipX (u (be t)),
    ← flipX_flipX (v (be t)), inner_flipX_flipX, inner_flipX_flipX, inner_flipX_flipX,
    inner_flipX_flipX, flipX_u_al, flipX_v_al, flipX_u_be, flipX_v_be, inner_neg_left,
    inner_neg_left]
  constructor <;> ring

/-- **Lemma 10.7.5**: `c̃_α(t) = 𝓡 c_β(θ − t)` and `c̃_β(t) = 𝓡 c_α(θ − t)`. -/
theorem contacts_reflPath (h0 : 0 < θ) (h1 : θ < π) {q : ℝ → ℝ²} {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hq : DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - t)) :
    cAl θ (Icc 0 θ) (reflPath θ q) t = mirrorR θ q (cBe θ (Icc 0 θ) q (θ - t)) ∧
      cBe θ (Icc 0 θ) (reflPath θ q) t = mirrorR θ q (cAl θ (Icc 0 θ) q (θ - t)) := by
  rw [cAl_eq h0 h1, cBe_eq h0 h1, cAl_eq h0 h1, cBe_eq h0 h1, derivWithin_reflPath h0 ht hq,
    mirrorR_add, mirrorR_add, mirrorR_add, mirrorR_add, flipX_smul, flipX_smul, reflPath]
  have e1 : u (al θ t) = flipX (u (be (θ - t))) := by rw [flipX_u_be, sub_sub_cancel]
  have e2 : v (al θ t) = -flipX (v (be (θ - t))) := by rw [flipX_v_be, sub_sub_cancel, neg_neg]
  have e3 : u (be t) = flipX (u (al θ (θ - t))) := by rw [flipX_u_al, sub_sub_cancel]
  have e4 : v (be t) = -flipX (v (al θ (θ - t))) := by rw [flipX_v_al, sub_sub_cancel, neg_neg]
  rw [e1, e2, e3, e4, inner_neg_left, inner_neg_left, inner_flipX_flipX, inner_flipX_flipX]
  constructor <;> module

/-- **Lemma 10.7.5**: `Ẽ_B(t) = 𝓡 E_D(θ − t)` and `Ẽ_D(t) = 𝓡 E_B(θ − t)`. -/
theorem tails_reflPath (h0 : 0 < θ) (h1 : θ < π) {q : ℝ → ℝ²} {t : ℝ} (ht : t ∈ Icc 0 θ)
    (hq : DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - t)) :
    tailEB θ (Icc 0 θ) (reflPath θ q) t = mirrorR θ q (tailED θ (Icc 0 θ) q (θ - t)) ∧
      tailED θ (Icc 0 θ) (reflPath θ q) t = mirrorR θ q (tailEB θ (Icc 0 θ) q (θ - t)) := by
  obtain ⟨c1, c2⟩ := contacts_reflPath h0 h1 ht hq
  rw [tailEB, tailED, tailEB, tailED, c1, c2, mirrorR_sub, mirrorR_sub, flipX_u_al, flipX_u_be,
    sub_sub_cancel]
  exact ⟨rfl, rfl⟩

/-! ## (a), (b) -/

/-- If `q(θ − t) = 𝓡 q(t)` on `[0, θ]`, then `q̃ = q` on `[0, θ]`. -/
theorem reflPath_eqOn_of_mirror {q : ℝ → ℝ²}
    (H : ∀ t ∈ Icc 0 θ, q (θ - t) = mirrorR θ q (q t)) :
    EqOn (reflPath θ q) q (Icc 0 θ) := by
  intro t ht
  have := H (θ - t) (mapsTo_const_sub_Icc θ ht)
  rw [sub_sub_cancel] at this
  rw [reflPath, ← this]

/-- **Lemma 10.7.5(a)**: for `q ∈ C¹[0, θ]`, `q(θ − t) = 𝓡 q(t)` for all
`t ∈ [0, θ]` if and only if `g(t) = f(θ − t)` for all `t ∈ [0, θ]`. -/
theorem lemma_10_7_5a (h0 : 0 < θ) (h1 : θ < π) {q : ℝ → ℝ²}
    (hq : ContDiffOn ℝ 1 q (Icc 0 θ)) :
    (∀ t ∈ Icc 0 θ, q (θ - t) = mirrorR θ q (q t)) ↔
      (∀ t ∈ Icc 0 θ, armG θ (Icc 0 θ) q t = armF θ (Icc 0 θ) q (θ - t)) := by
  have hdiff : ∀ s ∈ Icc 0 θ, DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - s) := fun s hs =>
    (hq.differentiableOn one_ne_zero) _ (mapsTo_const_sub_Icc θ hs)
  constructor
  · intro H t ht
    have hE := reflPath_eqOn_of_mirror H
    have ht' := mapsTo_const_sub_Icc θ ht
    have hd : derivWithin (reflPath θ q) (Icc 0 θ) (θ - t) = derivWithin q (Icc 0 θ) (θ - t) :=
      derivWithin_congr hE (hE ht')
    have := (arms_reflPath h0 ht' (hdiff _ ht')).1
    rw [sub_sub_cancel] at this
    rw [← this, armF, armF, hd]
  · intro H
    -- the velocities of `q̃` and `q` agree on `[0, θ]`
    have hv : ∀ t ∈ Icc 0 θ,
        derivWithin (reflPath θ q) (Icc 0 θ) t = derivWithin q (Icc 0 θ) t := by
      intro t ht
      have ht' := mapsTo_const_sub_Icc θ ht
      obtain ⟨hF, hG⟩ := bigFG_reflPath h0 ht (hdiff t ht)
      have hF' : bigF θ (Icc 0 θ) (reflPath θ q) t = bigF θ (Icc 0 θ) q t := by
        rw [hF, bigG, bigF, H _ ht', sub_sub_cancel]
      have hG' : bigG θ (Icc 0 θ) (reflPath θ q) t = bigG θ (Icc 0 θ) q t := by
        rw [hG, bigG, bigF, H _ ht]
      rw [vel_eq_bigG_bigF h0 h1, vel_eq_bigG_bigF h0 h1 _ q, hF', hG']
    have hrd : DifferentiableOn ℝ (reflPath θ q) (Icc 0 θ) := fun t ht =>
      (hasDerivWithinAt_reflPath (hdiff t ht).hasDerivWithinAt).differentiableWithinAt
    have hqd : DifferentiableOn ℝ q (Icc 0 θ) := hq.differentiableOn one_ne_zero
    have hconst := constant_of_derivWithin_zero (f := reflPath θ q - q) (hrd.sub hqd)
      (fun x hx => by
        have hx' := Ico_subset_Icc_self hx
        rw [derivWithin_sub (hrd x hx') (hqd x hx'), hv x hx', sub_self])
    have hhalf : θ / 2 ∈ Icc 0 θ := ⟨by linarith, by linarith⟩
    have hh : reflPath θ q (θ / 2) - q (θ / 2) = reflPath θ q 0 - q 0 := hconst _ hhalf
    rw [reflPath_half, sub_self] at hh
    intro t ht
    have ht2 : reflPath θ q (θ - t) - q (θ - t) = reflPath θ q 0 - q 0 :=
      hconst _ (mapsTo_const_sub_Icc θ ht)
    rw [← hh, sub_eq_zero, reflPath, sub_sub_cancel] at ht2
    exact ht2.symm

/-- **Lemma 10.7.5(b)**: if `q ∈ C¹[0, θ]` and `q(θ − t) = 𝓡 q(t)` on `[0, θ]`,
then `E_B(θ − t) = 𝓡 E_D(t)` and `c_α(θ − t) = 𝓡 c_β(t)` on `[0, θ]` (and, likewise,
`E_D(θ − t) = 𝓡 E_B(t)`, `c_β(θ − t) = 𝓡 c_α(t)`). -/
theorem lemma_10_7_5b (h0 : 0 < θ) (h1 : θ < π) {q : ℝ → ℝ²}
    (hq : ContDiffOn ℝ 1 q (Icc 0 θ)) (H : ∀ t ∈ Icc 0 θ, q (θ - t) = mirrorR θ q (q t)) :
    ∀ t ∈ Icc 0 θ,
      tailEB θ (Icc 0 θ) q (θ - t) = mirrorR θ q (tailED θ (Icc 0 θ) q t) ∧
      cAl θ (Icc 0 θ) q (θ - t) = mirrorR θ q (cBe θ (Icc 0 θ) q t) ∧
      tailED θ (Icc 0 θ) q (θ - t) = mirrorR θ q (tailEB θ (Icc 0 θ) q t) ∧
      cBe θ (Icc 0 θ) q (θ - t) = mirrorR θ q (cAl θ (Icc 0 θ) q t) := by
  intro t ht
  have hE := reflPath_eqOn_of_mirror H
  have ht' := mapsTo_const_sub_Icc θ ht
  have hdiff : DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - (θ - t)) := by
    rw [sub_sub_cancel]; exact (hq.differentiableOn one_ne_zero) t ht
  have hd : derivWithin (reflPath θ q) (Icc 0 θ) (θ - t) = derivWithin q (Icc 0 θ) (θ - t) :=
    derivWithin_congr hE (hE ht')
  have hp : reflPath θ q (θ - t) = q (θ - t) := hE ht'
  obtain ⟨c1, c2⟩ := contacts_reflPath h0 h1 ht' hdiff
  obtain ⟨e1, e2⟩ := tails_reflPath h0 h1 ht' hdiff
  rw [sub_sub_cancel] at c1 c2 e1 e2
  have hcA : cAl θ (Icc 0 θ) (reflPath θ q) (θ - t) = cAl θ (Icc 0 θ) q (θ - t) := by
    simp only [cAl, cornerY, armF, hd, hp]
  have hcB : cBe θ (Icc 0 θ) (reflPath θ q) (θ - t) = cBe θ (Icc 0 θ) q (θ - t) := by
    simp only [cBe, cornerY, armG, hd, hp]
  have htB : tailEB θ (Icc 0 θ) (reflPath θ q) (θ - t) = tailEB θ (Icc 0 θ) q (θ - t) := by
    rw [tailEB, tailEB, hcA]
  have htD : tailED θ (Icc 0 θ) (reflPath θ q) (θ - t) = tailED θ (Icc 0 θ) q (θ - t) := by
    rw [tailED, tailED, hcB]
  rw [hcA] at c1
  rw [hcB] at c2
  rw [htB] at e1
  rw [htD] at e2
  exact ⟨e1, c1, e2, c2⟩

/-! ## (c) -/

/-- The left side of (g:ode) under reflection:
`odeLHS(P.swap, t, −Λ q₁, Λ q₂) = Λ odeLHS(P, θ − t, q₁, q₂)`. -/
theorem odeLHS_flip (θ : ℝ) (P : GPhase) (t : ℝ) (q1 q2 : ℝ²) :
    odeLHS θ P.swap t (-flipX q1) (flipX q2) = flipX (odeLHS θ P (θ - t) q1 q2) := by
  ext i; fin_cases i <;> simp [odeLHS, matM, inner_eq, flipX, rotJ] <;> ring

/-- (c), one direction. -/
theorem phaseODE_reflPath_of (P : GPhase) {q : ℝ → ℝ²} {a b : ℝ}
    (hP : PhaseODE θ P q (θ - b) (θ - a)) : PhaseODE θ P.swap (reflPath θ q) a b := by
  obtain ⟨hc, hode⟩ := hP
  have hmap : MapsTo (fun s => θ - s) (Ioo a b) (Ioo (θ - b) (θ - a)) :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc' : ContDiffOn ℝ 2 (reflPath θ q) (Ioo a b) := by
    rw [reflPath_eq]
    exact ((flipXL.contDiff.comp_contDiffOn (hc.comp
      ((contDiff_const (c := θ)).sub contDiff_id).contDiffOn hmap)).add contDiffOn_const)
  have hU : IsOpen (Ioo (θ - b) (θ - a)) := isOpen_Ioo
  have hc2 : ContDiffOn ℝ (1 + 1) q (Ioo (θ - b) (θ - a)) := by rwa [one_add_one_eq_two]
  rw [contDiffOn_succ_iff_deriv_of_isOpen hU] at hc2
  have hd1 : ∀ s ∈ Ioo a b, HasDerivAt (reflPath θ q) (-flipX (deriv q (θ - s))) s := by
    intro s hs
    have hq : HasDerivAt q (deriv q (θ - s)) (θ - s) :=
      ((hc2.1 _ (hmap hs)).differentiableAt (hU.mem_nhds (hmap hs))).hasDerivAt
    have H := (flipXL.hasFDerivAt.comp_hasDerivAt s (hq.comp_const_sub θ s)).add_const
      (!₂[2 * q (θ / 2) 0, 0])
    rw [reflPath_eq]
    refine H.congr_deriv ?_
    simp [flipX_neg]
  refine ⟨hc', fun s hs => ?_⟩
  have heq : deriv (reflPath θ q) =ᶠ[𝓝 s] fun x => -flipXL (deriv q (θ - x)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    rw [(hd1 x hx).deriv, flipXL_apply]
  have hq2 : HasDerivAt (deriv q) (deriv (deriv q) (θ - s)) (θ - s) :=
    (((hc2.2.2.differentiableOn one_ne_zero) _ (hmap hs)).differentiableAt
      (hU.mem_nhds (hmap hs))).hasDerivAt
  have hd : HasDerivAt (fun x => -flipXL (deriv q (θ - x)))
      (-flipXL (-deriv (deriv q) (θ - s))) s :=
    (flipXL.hasFDerivAt.comp_hasDerivAt s (hq2.comp_const_sub θ s)).neg
  rw [(hd1 s hs).deriv, heq.deriv_eq, hd.deriv, map_neg, neg_neg, flipXL_apply, odeLHS_flip,
    hode (θ - s) (hmap hs), ← flipXL_apply, map_zero]

/-- **Lemma 10.7.5(c)**: `q` satisfies (g:ode) with phase `(δ_D, δ_B; δ_q)` on
`(θ − b, θ − a)` if and only if `q̃` satisfies it with phase `(δ_B, δ_D; δ_q)` on `(a, b)`. -/
theorem lemma_10_7_5c (P : GPhase) (q : ℝ → ℝ²) (a b : ℝ) :
    PhaseODE θ P q (θ - b) (θ - a) ↔ PhaseODE θ P.swap (reflPath θ q) a b := by
  refine ⟨phaseODE_reflPath_of P, fun h => ?_⟩
  have h' : PhaseODE θ P.swap (reflPath θ q) (θ - (θ - a)) (θ - (θ - b)) := by
    rwa [sub_sub_cancel, sub_sub_cancel]
  simpa [reflPath_reflPath] using phaseODE_reflPath_of P.swap h'

/-- **Lemma 10.7.5 (Reflection)**, Section 10.7, collected. For `q ∈ C¹[0, θ]`, the
reflected path `q̃(t) = 𝓡 q(θ − t)` has arms `f̃(t) = g(θ − t)`, `g̃(t) = f(θ − t)`, curves
`c̃_α(t) = 𝓡 c_β(θ − t)`, `Ẽ_B(t) = 𝓡 E_D(θ − t)` on `[0, θ]`, and radii
`ρ̃_α(t) = ρ_β(θ − t)`, `ρ̃_β(t) = ρ_α(θ − t)` at every `t ∈ (0, θ)` with `θ − t ∉ Z`, where
`q` is `C²` on `[0, θ] ∖ Z`, `Z` finite; and (a)–(c) hold. -/
theorem lemma_10_7_5 (h0 : 0 < θ) (h1 : θ < π) {Z : Set ℝ} (hZ : Z.Finite) {q : ℝ → ℝ²}
    (hq1 : ContDiffOn ℝ 1 q (Icc 0 θ)) (hq2 : ContDiffOn ℝ 2 q (Icc 0 θ \ Z)) :
    (∀ t ∈ Icc 0 θ,
      armF θ (Icc 0 θ) (reflPath θ q) t = armG θ (Icc 0 θ) q (θ - t) ∧
      armG θ (Icc 0 θ) (reflPath θ q) t = armF θ (Icc 0 θ) q (θ - t) ∧
      cAl θ (Icc 0 θ) (reflPath θ q) t = mirrorR θ q (cBe θ (Icc 0 θ) q (θ - t)) ∧
      tailEB θ (Icc 0 θ) (reflPath θ q) t = mirrorR θ q (tailED θ (Icc 0 θ) q (θ - t))) ∧
    (∀ t ∈ Ioo 0 θ, θ - t ∉ Z →
      rhoAl θ (Icc 0 θ) (reflPath θ q) t = rhoBe θ (Icc 0 θ) q (θ - t) ∧
      rhoBe θ (Icc 0 θ) (reflPath θ q) t = rhoAl θ (Icc 0 θ) q (θ - t)) ∧
    ((∀ t ∈ Icc 0 θ, q (θ - t) = mirrorR θ q (q t)) ↔
      (∀ t ∈ Icc 0 θ, armG θ (Icc 0 θ) q t = armF θ (Icc 0 θ) q (θ - t))) ∧
    ((∀ t ∈ Icc 0 θ, q (θ - t) = mirrorR θ q (q t)) →
      ∀ t ∈ Icc 0 θ, tailEB θ (Icc 0 θ) q (θ - t) = mirrorR θ q (tailED θ (Icc 0 θ) q t) ∧
        cAl θ (Icc 0 θ) q (θ - t) = mirrorR θ q (cBe θ (Icc 0 θ) q t)) ∧
    (∀ (P : GPhase) (a b : ℝ),
      PhaseODE θ P q (θ - b) (θ - a) ↔ PhaseODE θ P.swap (reflPath θ q) a b) := by
  have hdiff : ∀ s ∈ Icc 0 θ, DifferentiableWithinAt ℝ q (Icc 0 θ) (θ - s) := fun s hs =>
    (hq1.differentiableOn one_ne_zero) _ (mapsTo_const_sub_Icc θ hs)
  refine ⟨fun t ht => ?_, fun t ht hZt => ?_, lemma_10_7_5a h0 h1 hq1,
    fun H t ht => ?_, fun P a b => lemma_10_7_5c P q a b⟩
  · obtain ⟨a1, a2⟩ := arms_reflPath h0 ht (hdiff t ht)
    exact ⟨a1, a2, (contacts_reflPath h0 h1 ht (hdiff t ht)).1,
      (tails_reflPath h0 h1 ht (hdiff t ht)).1⟩
  · have hm : θ - t ∈ interior (Icc 0 θ) \ Z := by
      rw [interior_Icc]; exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hZt⟩
    obtain ⟨-, h2, -⟩ := c2_point hZ hq2 hm
    exact radii_reflPath h0 hq1 ht h2
  · obtain ⟨e1, e2, -, -⟩ := lemma_10_7_5b h0 h1 hq1 H t ht
    exact ⟨e1, e2⟩

/-! ## Translations -/

theorem derivWithin_translate (D : Set ℝ) (q : ℝ → ℝ²) (e : ℝ²) :
    derivWithin (fun s => q s + e) D = derivWithin q D := by
  funext t; exact derivWithin_add_const e

/-- **Translations** (Section 10.7): the path `q + e` has the same arms, `F`, `G` and
radii as `q`. -/
theorem translate_arms (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (e : ℝ²) :
    armF θ D (fun s => q s + e) = armF θ D q ∧ armG θ D (fun s => q s + e) = armG θ D q ∧
    bigF θ D (fun s => q s + e) = bigF θ D q ∧ bigG θ D (fun s => q s + e) = bigG θ D q ∧
    rhoAl θ D (fun s => q s + e) = rhoAl θ D q ∧ rhoBe θ D (fun s => q s + e) = rhoBe θ D q := by
  refine ⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_, funext fun t => ?_,
    funext fun t => ?_, funext fun t => ?_⟩ <;>
  simp only [armF, armG, bigF, bigG, rhoAl, rhoBe, derivWithin_translate]

/-- **Translations** (Section 10.7): the curves `y, c_α, c_β, E_B, E_D` of `q + e` are
those of `q` translated by `e`, and so is the reflection: `𝓡_{q+e}(z + e) = 𝓡_q(z) + e`. -/
theorem translate_curves (θ : ℝ) (D : Set ℝ) (q : ℝ → ℝ²) (e : ℝ²) (t : ℝ) :
    cornerY θ (fun s => q s + e) t = cornerY θ q t + e ∧
    cAl θ D (fun s => q s + e) t = cAl θ D q t + e ∧
    cBe θ D (fun s => q s + e) t = cBe θ D q t + e ∧
    tailEB θ D (fun s => q s + e) t = tailEB θ D q t + e ∧
    tailED θ D (fun s => q s + e) t = tailED θ D q t + e ∧
    ∀ z : ℝ², mirrorR θ (fun s => q s + e) (z + e) = mirrorR θ q z + e := by
  obtain ⟨hf, hg, -⟩ := translate_arms θ D q e
  refine ⟨?_, ?_, ?_, ?_, ?_, fun z => ?_⟩
  · simp only [cornerY]; abel
  · simp only [cAl, cornerY, hf]; abel
  · simp only [cBe, cornerY, hg]; abel
  · simp only [tailEB, cAl, cornerY, hf]; abel
  · simp only [tailED, cBe, cornerY, hg]; abel
  · ext i; fin_cases i <;> simp [mirrorR]; ring

/-- **Translations** (Section 10.7): the wedge of `q + e` is the translated wedge. -/
theorem translate_wedge (θ : ℝ) (q : ℝ → ℝ²) (e : ℝ²) (t : ℝ) :
    wedge θ (fun s => q s + e) t = (· + e) '' wedge θ q t := by
  ext z
  simp only [wedge, mem_ofPred_eq, mem_image]
  constructor
  · intro h
    refine ⟨z - e, ?_, sub_add_cancel z e⟩
    rwa [show z - e - q t = z - (q t + e) by abel]
  · rintro ⟨x, hx, rfl⟩
    rwa [show x + e - (q t + e) = x - q t by abel]

/-- **Translations** (Section 10.7): for a horizontal vector `e` (`e_y = 0`),
`S(q + e) = S(q) + e`. (The strip `P` of the definition is fixed; only horizontal translations
preserve it. The section uses `e = (τ, 0)`.) -/
theorem translate_sofa (θ : ℝ) (q : ℝ → ℝ²) {e : ℝ²} (he : e 1 = 0) :
    sofa θ (fun s => q s + e) = (· + e) '' sofa θ q := by
  ext z
  simp only [sofa, wedge, Hstrip, mem_inter_iff, mem_iInter, Set.mem_sdiff, mem_ofPred_eq, mem_image]
  have key : ∀ x t, x - q t = x + e - (q t + e) := fun x t => by abel
  constructor
  · rintro ⟨hP, h⟩
    refine ⟨z - e, ⟨?_, fun t ht => ?_⟩, sub_add_cancel z e⟩
    · simp only [PiLp.sub_apply, he, sub_zero]; exact hP
    · rw [key (z - e) t, sub_add_cancel]; exact h t ht
  · rintro ⟨x, ⟨hP, h⟩, rfl⟩
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [PiLp.add_apply, he, add_zero]; exact hP
    · rw [← key x t]; exact h t ht

/-- **Translations** (Section 10.7), the cap part: a horizontal translate of a θ-cap
is a θ-cap (`t845_isCapθ_translate`), and its corner path is the translated corner path
(`innerC_translate`): `q_{K + e} = q_K + e`. -/
theorem translate_cap {K : Set ℝ²} (hK : IsCapθ θ θ K) (hs : sin θ ≠ 0) (x : ℝ) :
    IsCapθ θ θ ((· + !₂[x, 0]) '' K) ∧
      ∀ t, innerC θ ((· + !₂[x, 0]) '' K) t = innerC θ K t + !₂[x, 0] :=
  ⟨Paper.t845_isCapθ_translate hK x, fun t =>
    Obtuse.PatternI.Ch19T1962.innerC_translate hK.isCompact hK.nonempty hs _ t⟩

end AngledSofa.Paper.G107
