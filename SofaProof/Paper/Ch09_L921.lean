import SofaProof.Acute.AleQ

/-!
# Lemma 9.2.1: signed areas of segments

For `p, q ∈ ℝ²` put `J(p, q) = ½ p × q` (`Acute.segJ`), and `ℓ(ψ, h) = {p : p · u_ψ = h}`.

**Lemma 9.2.1.** (a) The oriented segment from `p` to `q` has `J = J(p, q)`. If
`p, q ∈ ℓ(ψ, h)` and `q − p = d v_ψ`, then `J(p, q) = hd/2`. Hence
`J(p₁, p₃) = J(p₁, p₂) + J(p₂, p₃)` for collinear `p₁, p₂, p₃`, and `J(p, q) = 0` if `p, q` and
`O` are collinear.
(b) If `p ∈ {y = 0}` and `q ∈ {y = 1}`, then `J(p, q) = p₁/2`. If `p, q ∈ {y = 1}`, then
`J(p, q) = (p₁ − q₁)/2`.

## Formalization

The signed area of the oriented segment is the curve-area functional
`J(x) = ½ ∫₀¹ x × x' dt` (`Acute.curveJ`) of its linear parametrization `x(t) = p + t(q − p)`
(the Lipschitz case of the definition of Section 9.2). Collinearity is Mathlib's `Collinear ℝ`.
Coordinates are 0-indexed: the printed `p₁, p₂` are `p 0, p 1`.

## Proof (as printed)

(a) With `x(t) = p + t(q − p)`, `J = ½ ∫₀¹ x × (q − p) dt = ½ p × (q − p) = ½ p × q`. If
`q − p = d v_ψ`, then `p × q = d (p × v_ψ) = d (p · u_ψ) = dh`. Additivity follows since `d` is
additive along the line. (b) is `p × q = p₁ q₂ − p₂ q₁`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- The linear parametrization `x(t) = p + t(q − p)` of the oriented segment from `p` to `q`. -/
def lemma921Seg (p q : ℝ²) (t : ℝ) : ℝ² := p + t • (q - p)

/-- **Lemma 9.2.1 (a)**: the oriented segment from `p` to `q` has `J = J(p, q)`. -/
theorem lemma921_seg (p q : ℝ²) : Acute.curveJ (lemma921Seg p q) 0 1 = Acute.segJ p q := by
  have hd : ∀ t, deriv (lemma921Seg p q) t = q - p := fun t => by
    have : HasDerivAt (lemma921Seg p q) ((1 : ℝ) • (q - p)) t :=
      ((hasDerivAt_id t).smul_const (q - p)).const_add p
    rw [this.deriv, one_smul]
  have hc : ∀ t, Acute.cross (lemma921Seg p q t) (deriv (lemma921Seg p q) t) = Acute.cross p q := fun t => by
    rw [hd]
    simp only [lemma921Seg, Acute.cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring
  simp only [Acute.curveJ, hc, intervalIntegral.integral_const, sub_zero, one_smul, Acute.segJ]

/-- **Lemma 9.2.1 (a)**: if `p, q ∈ ℓ(ψ, h)` and `q − p = d v_ψ`, then `J(p, q) = hd/2`. -/
theorem lemma921_line {p q : ℝ²} {ψ h d : ℝ} (hp : ⟪p, u ψ⟫ = h) (hq : q - p = d • v ψ) :
    Acute.segJ p q = h * d / 2 := by
  have eq : q = p + d • v ψ := by rw [← hq]; abel
  rw [inner_eq, u_coord_zero, u_coord_one] at hp
  rw [eq]
  simp only [Acute.segJ, Acute.cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v_coord_zero,
    v_coord_one]
  rw [← hp]; ring

/-- **Lemma 9.2.1 (a)**: `J(p₁, p₃) = J(p₁, p₂) + J(p₂, p₃)` for collinear `p₁, p₂, p₃`. -/
theorem lemma921_add {p₁ p₂ p₃ : ℝ²} (h : Collinear ℝ {p₁, p₂, p₃}) :
    Acute.segJ p₁ p₃ = Acute.segJ p₁ p₂ + Acute.segJ p₂ p₃ := by
  obtain ⟨w, hw⟩ := (collinear_iff_of_mem (p₀ := p₁) (by simp)).1 h
  obtain ⟨a, ha⟩ := hw p₂ (by simp)
  obtain ⟨b, hb⟩ := hw p₃ (by simp)
  rw [ha, hb]
  simp only [vadd_eq_add, Acute.segJ, Acute.cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Lemma 9.2.1 (a)**: `J(p, q) = 0` if `p, q` and `O` are collinear. -/
theorem lemma921_origin {p q : ℝ²} (h : Collinear ℝ {0, p, q}) : Acute.segJ p q = 0 := by
  obtain ⟨w, hw⟩ := (collinear_iff_of_mem (p₀ := (0 : ℝ²)) (by simp)).1 h
  obtain ⟨a, ha⟩ := hw p (by simp)
  obtain ⟨b, hb⟩ := hw q (by simp)
  rw [vadd_eq_add, add_zero] at ha hb
  rw [ha, hb]
  simp only [Acute.segJ, Acute.cross, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Lemma 9.2.1 (b)**: if `p ∈ {y = 0}` and `q ∈ {y = 1}`, then `J(p, q) = p₁/2`. -/
theorem lemma921_floor_top {p q : ℝ²} (hp : p 1 = 0) (hq : q 1 = 1) : Acute.segJ p q = p 0 / 2 := by
  simp only [Acute.segJ, Acute.cross, hp, hq]; ring

/-- **Lemma 9.2.1 (b)**: if `p, q ∈ {y = 1}`, then `J(p, q) = (p₁ − q₁)/2`. -/
theorem lemma921_top_top {p q : ℝ²} (hp : p 1 = 1) (hq : q 1 = 1) :
    Acute.segJ p q = (p 0 - q 0) / 2 := by
  simp only [Acute.segJ, Acute.cross, hp, hq]; ring

/-- **Lemma 9.2.1**, all printed claims together. -/
theorem lemma921 :
    (∀ p q : ℝ², Acute.curveJ (lemma921Seg p q) 0 1 = Acute.segJ p q) ∧
    (∀ (p q : ℝ²) (ψ h d : ℝ), ⟪p, u ψ⟫ = h → ⟪q, u ψ⟫ = h → q - p = d • v ψ →
      Acute.segJ p q = h * d / 2) ∧
    (∀ p₁ p₂ p₃ : ℝ², Collinear ℝ {p₁, p₂, p₃} → Acute.segJ p₁ p₃ = Acute.segJ p₁ p₂ + Acute.segJ p₂ p₃) ∧
    (∀ p q : ℝ², Collinear ℝ {0, p, q} → Acute.segJ p q = 0) ∧
    (∀ p q : ℝ², p 1 = 0 → q 1 = 1 → Acute.segJ p q = p 0 / 2) ∧
    (∀ p q : ℝ², p 1 = 1 → q 1 = 1 → Acute.segJ p q = (p 0 - q 0) / 2) :=
  ⟨lemma921_seg, fun _ _ _ _ _ hp _ hd => lemma921_line hp hd, fun _ _ _ => lemma921_add,
    fun _ _ => lemma921_origin, fun _ _ => lemma921_floor_top, fun _ _ => lemma921_top_top⟩

end AngledSofa.Paper
