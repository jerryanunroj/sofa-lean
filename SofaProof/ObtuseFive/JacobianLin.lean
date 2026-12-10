import SofaProof.ObtuseFive.LocalBranchRed

/-!
# Elimination of the moment equations in a partial Jacobian (linear algebra)

The pivot structure used in Section 16.4.3 ("Eliminating `u, v` by the moment equations and
`d` by the cut equation preserves simplicity, since the moment matrix is invertible") and in
Section 16.4.1 ("two nonzero pivots ... the remaining pivot").

Suppose the partial Jacobian `N` of a system factors as
`N δ = (DJ (δ.1, a δ), DI (a δ), DR (a δ))`. Here `a` is the derivative of the change of
coordinates `c ↦ (L, u, v)`, the two moment rows `DI` and `DR` depend only on `(L, u, v)`, and
the junction row `DJ` also depends on `φ = δ.1`. Then `N` is invertible as soon as three pivots
are nonzero:
* `det a`, the phase pivot (the change of coordinates is invertible);
* the moment matrix, the `(u, v)` block of the moment rows;
* the crossing derivative `crossK`, the derivative of the junction along the solutions of the
  linearized moment equations.
-/

noncomputable section

namespace AngledSofa.ObtuseFive

open Real

local notation "E3" => ℝ × ℝ × ℝ

/-- The moment matrix: the `(u, v)` block of the two moment rows. -/
def momDet (DI DR : E3 →L[ℝ] ℝ) : ℝ :=
  DI (0, 1, 0) * DR (0, 0, 1) - DI (0, 0, 1) * DR (0, 1, 0)

/-- The direction `(1, u_L, v_L)` that solves the linearized moment equations with `δL = 1`. -/
def momDir (DI DR : E3 →L[ℝ] ℝ) : E3 :=
  (1, -(DR (0, 0, 1) * DI (1, 0, 0) - DI (0, 0, 1) * DR (1, 0, 0)) / momDet DI DR,
    -(DI (0, 1, 0) * DR (1, 0, 0) - DR (0, 1, 0) * DI (1, 0, 0)) / momDet DI DR)

/-- **The crossing derivative**: the junction row along the direction `momDir`, with the
response `Φ_L = (a⁻¹ (momDir)).1` of the phase angle. -/
def crossK (a : E3 →L[ℝ] E3) (DJ : ℝ × E3 →L[ℝ] ℝ) (DI DR : E3 →L[ℝ] ℝ) : ℝ :=
  DJ ((a.inverse (momDir DI DR)).1, momDir DI DR)

theorem det_ne_zero_of_injective {N : E3 →L[ℝ] E3} (h : Function.Injective N) :
    LinearMap.det (N : E3 →ₗ[ℝ] E3) ≠ 0 := by
  have hb : Function.Bijective (N : E3 →ₗ[ℝ] E3) :=
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  have hu : IsUnit (N : E3 →ₗ[ℝ] E3) := (Module.End.isUnit_iff _).mpr hb
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero

theorem clm_apply3 (D : E3 →L[ℝ] ℝ) (x y z : ℝ) :
    D (x, y, z) = x * D (1, 0, 0) + y * D (0, 1, 0) + z * D (0, 0, 1) := by
  have : ((x, y, z) : E3) = x • ((1, 0, 0) : E3) + y • ((0, 1, 0) : E3) + z • ((0, 0, 1) : E3) := by
    ext <;> simp
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- **Elimination of the moment equations**: the three pivots give an invertible Jacobian. -/
theorem det_ne_zero_of_pivots {N a : E3 →L[ℝ] E3} {DJ : ℝ × E3 →L[ℝ] ℝ} {DI DR : E3 →L[ℝ] ℝ}
    (hN : ∀ δ, N δ = (DJ (δ.1, a δ), DI (a δ), DR (a δ)))
    (ha : LinearMap.det (a : E3 →ₗ[ℝ] E3) ≠ 0) (hA : momDet DI DR ≠ 0)
    (hK : crossK a DJ DI DR ≠ 0) : LinearMap.det (N : E3 →ₗ[ℝ] E3) ≠ 0 := by
  have hai := isInvertible_of_det_ne ha
  refine det_ne_zero_of_injective ((injective_iff_map_eq_zero N).mpr fun δ hδ => ?_)
  rw [hN] at hδ
  have hJ : DJ (δ.1, a δ) = 0 := congrArg Prod.fst hδ
  have hI : DI (a δ) = 0 := congrArg (fun x : E3 => x.2.1) hδ
  have hR : DR (a δ) = 0 := congrArg (fun x : E3 => x.2.2) hδ
  rcases hp : a δ with ⟨l, p, q⟩
  rw [hp] at hI hR hJ
  rw [clm_apply3] at hI hR
  have hp' : p = l * (momDir DI DR).2.1 := by
    simp only [momDir]
    rw [mul_div_assoc', eq_div_iff hA]
    unfold momDet
    linear_combination DR (0, 0, 1) * hI - DI (0, 0, 1) * hR
  have hq' : q = l * (momDir DI DR).2.2 := by
    simp only [momDir]
    rw [mul_div_assoc', eq_div_iff hA]
    unfold momDet
    linear_combination DI (0, 1, 0) * hR - DR (0, 1, 0) * hI
  have hpe : a δ = l • momDir DI DR := by
    rw [hp]; ext <;> simp [momDir, hp', hq']
  have hδe : δ = l • a.inverse (momDir DI DR) := by
    rw [← map_smul, ← hpe, hai.inverse_apply_self]
  have hJ' : l * crossK a DJ DI DR = 0 := by
    rw [← hJ, crossK, ← smul_eq_mul, ← map_smul, hδe, hp', hq']
    congr 1
    ext <;> simp [momDir]
  have hl : l = 0 := (mul_eq_zero.mp hJ').resolve_right hK
  rw [hδe, hl, zero_smul]

end AngledSofa.ObtuseFive
