import SofaProof.Obtuse.PatternI.S1948Kin
import SofaProof.Obtuse.PatternI.S1959Lem1954c

/-!
# Lemma 19.4.7 (wedges in the cap)

`wedge_sub_cap` is **Lemma 19.4.7**: for a tight regular cap `K` and `0 < t < θ` with
`0 < q₂(t) ≤ 1`, `A_{V_R}(t) ≥ 0` and `B_{V_L}(t) ≥ 0`, the part `W(t) ∩ {p₂ > 0}` of the
wedge above the floor lies in `K`. It is proved from Lemma 19.1.1 (`Lem1911`), following the
printed proof:

* the floor formulas give `V_{L,1} ≤ X_β(t)_1 < X_α(t)_1 ≤ V_{R,1}`, so the base of the
  triangle `W(t) ∩ {p₂ > 0}` lies in the floor edge of `K`;
* if the apex `q(t)` were outside `K`, the segment from the midpoint of the base toward the
  apex would leave `K` at a boundary point strictly inside the triangle, at a height strictly
  between `0` and `1`; by Lemma 19.1.1 that point is outside `N(K)`, although it lies in
  `W(t)`.

We also record the coordinate forms of the wall functions (`wallAz_coord`, `wallBz_coord`).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Coordinates of the wall functions -/

theorem wallAz_coord (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallAz θ K z t =
      (z 0 - innerC θ K t 0) * sin (θ - t) + (z 1 - cornerH θ K t) * cos (θ - t) := by
  unfold wallAz cornerH; rw [Acute.inner_u_al]; simp only [PiLp.sub_apply]

theorem wallBz_coord (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallBz θ K z t =
      -((z 0 - innerC θ K t 0) * sin t) + (z 1 - cornerH θ K t) * cos t := by
  unfold wallBz cornerH; rw [Acute.inner_u_be]; simp only [PiLp.sub_apply]

theorem sin_eq_add (θ t : ℝ) : sin θ = sin t * cos (θ - t) + cos t * sin (θ - t) := by
  have := sin_add t (θ - t); rwa [add_sub_cancel] at this

/-- `s z₂ − s q₂ = sin t · A_z + sin(θ − t) · B_z`. -/
theorem sin_mul_sub_cornerH (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    sin θ * (z 1 - cornerH θ K t) =
      sin t * wallAz θ K z t + sin (θ - t) * wallBz θ K z t := by
  rw [wallAz_coord, wallBz_coord, sin_eq_add θ t]; ring

/-! ## Lemma 19.4.7 -/

/-- A convex combination of three points of a convex set lies in it. -/
theorem convex_three_mem {S : Set ℝ²} (hS : Convex ℝ S) {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ S)
    (h₂ : p₂ ∈ S) (h₃ : p₃ ∈ S) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hc : c₁ + c₂ + c₃ = 1) : c₁ • p₁ + c₂ • p₂ + c₃ • p₃ ∈ S := by
  have h := hS.sum_mem (t := Finset.univ) (w := ![c₁, c₂, c₃]) (z := ![p₁, p₂, p₃])
    (fun i _ => by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using hc)
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three, add_assoc] using h

/-- The first coordinate of the barycentric decomposition of a point of the wedge. -/
theorem tri_combo_zero {z0 z1 q0 h s1 s2 c1 c2 S : ℝ} (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (hh : h ≠ 0) (hS0 : S ≠ 0) (hS : S = s1 * c2 + c1 * s2) :
    z0 = z1 / h * q0 + -(s2 * (-((z0 - q0) * s1) + (z1 - h) * c1)) / (S * h) * (q0 + h * c2 / s2) +
      -(s1 * ((z0 - q0) * s2 + (z1 - h) * c2)) / (S * h) * (q0 - h * c1 / s1) := by
  field_simp
  rw [hS]
  ring

/-- **Lemma 19.4.7** (wedges in the cap). Let `K` be a tight regular cap and `0 < t < θ` with
`0 < q₂(t) ≤ 1`, `A_{V_R}(t) ≥ 0` and `B_{V_L}(t) ≥ 0`. Then `W(t) ∩ {p₂ > 0} ⊆ K`. -/
theorem wedge_sub_cap (hθ1 : π / 2 < θ) (hθπ : θ < π) (h11 : Lem1911 θ) (hT : IsTight θ K)
    (hK : IsRegularCapI θ K) {t : ℝ} (ht0 : 0 < t) (htθ : t < θ) (hq0 : 0 < cornerH θ K t)
    (hq1 : cornerH θ K t ≤ 1) (hVR : 0 ≤ wallAz θ K (vRI K) t)
    (hVL : 0 ≤ wallBz θ K (vLI K) t) {z : ℝ²} (hz : z ∈ wedgeS θ K t) (hz1 : 0 < z 1) :
    z ∈ K := by
  have hC := hK.isCap
  have hKc := hC.isCompact
  have hcv := hC.convex
  have hg := hK.grounded
  obtain ⟨T, hTK, hT1⟩ := exists_top_point hC
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hs1 : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hs2 : 0 < sin (θ - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin := sin_eq_add θ t
  set q := innerC θ K t with hqdef
  set h := cornerH θ K t with hhdef
  have hq1' : q 1 = h := rfl
  set s1 := sin t
  set s2 := sin (θ - t)
  set c1 := cos t
  set c2 := cos (θ - t)
  -- the feet
  set xR := q 0 + h * c2 / s2 with hxR
  set xL := q 0 - h * c1 / s1 with hxL
  have hVR' : xR ≤ vRI K 0 := by
    rw [wallAz_coord, vRI_one] at hVR
    have : h * c2 / s2 * s2 = h * c2 := by field_simp
    have : (vRI K 0 - q 0 - h * c2 / s2) * s2 ≥ 0 := by nlinarith
    have := nonneg_of_mul_nonneg_left this hs2
    linarith
  have hVL' : vLI K 0 ≤ xL := by
    rw [wallBz_coord, vLI_one] at hVL
    have : h * c1 / s1 * s1 = h * c1 := by field_simp
    have : (q 0 - h * c1 / s1 - vLI K 0) * s1 ≥ 0 := by nlinarith
    have := nonneg_of_mul_nonneg_left this hs1
    linarith
  have hLR : xL < xR := by
    have e : (xR - xL) * (s1 * s2) = h * sin θ := by
      rw [hxR, hxL, hsin]; field_simp; ring
    have : 0 < (xR - xL) * (s1 * s2) := by rw [e]; exact mul_pos hq0 hs
    have := pos_of_mul_pos_left this (mul_pos hs1 hs2).le
    linarith
  have hfloor : ∀ x, xL ≤ x → x ≤ xR → (!₂[x, 0] : ℝ²) ∈ K := fun x h1 h2 =>
    floor_mem_of_between hKc hcv hg (by simp) (by rw [vec_coord_zero]; linarith) (by rw [vec_coord_zero]; linarith)
  -- wall values on the floor
  have hAfl : ∀ x, wallAz θ K !₂[x, 0] t = (x - xR) * s2 := by
    intro x; rw [wallAz_coord, vec_coord_zero, vec_coord_one, hxR]; field_simp; ring
  have hBfl : ∀ x, wallBz θ K !₂[x, 0] t = (xL - x) * s1 := by
    intro x; rw [wallBz_coord, vec_coord_zero, vec_coord_one, hxL]; field_simp; ring
  -- Step 1: the apex lies in `K`
  have hqK : q ∈ K := by
    by_contra hqK
    set f0 := (xL + xR) / 2 with hf0
    set f : ℝ² := !₂[f0, 0]
    have hfK : f ∈ K := hfloor f0 (by linarith) (by linarith)
    set d : ℝ² := q - f
    have hd1 : d 1 = h := by simp [d, f, hq1']
    have hd0 : d 0 = q 0 - f0 := by simp [d, f]
    set n : ℝ² := !₂[-(d 1), d 0]
    have hdn : ⟪d, n⟫ = 0 := by rw [inner_eq]; simp [n]; ring
    obtain ⟨p, hpK, hpc, hcase, hmax⟩ := exists_chord_top hKc hcv hg hC.subset hTK hT1 hdn
      (by rw [hd1]; exact hq0) hfK rfl
    obtain ⟨ε, hε, hεK⟩ := exists_up_of_floor_interior hKc hcv hg hTK hT1 (d := d) (p := f)
      (by rw [hd1]; exact hq0) (by simp [f]) (by rw [vec_coord_zero]; linarith)
      (by rw [vec_coord_zero]; linarith)
    have hεc : ⟪f + ε • d, n⟫ = ⟪f, n⟫ := by
      rw [inner_add_left, inner_smul_left, hdn]; simp
    have hp1 : ε * h ≤ p 1 := by
      have := hmax _ hεK hεc
      simpa [f, hd1] using this
    have hp1pos : 0 < p 1 := lt_of_lt_of_le (mul_pos hε hq0) hp1
    -- `p = f + σ d`
    set σ := p 1 / h
    have hpc' : -(p 0 * h) + p 1 * (q 0 - f0) = -(f0 * h) := by
      have := hpc; rw [inner_eq, inner_eq] at this
      simpa [n, hd1, hd0, f] using this
    have hp0 : p 0 = f0 + σ * (q 0 - f0) := by
      simp only [σ]; field_simp; linarith
    have hpσ : p 1 = σ * h := by simp only [σ]; field_simp
    have hσ0 : 0 < σ := div_pos hp1pos hq0
    have hσ1 : σ < 1 := by
      by_contra hσ
      push Not at hσ
      apply hqK
      have hmem := hcv hfK hpK (a := 1 - 1 / σ) (b := 1 / σ)
        (by rw [sub_nonneg, div_le_one hσ0]; exact hσ) (by positivity) (by ring)
      convert hmem using 1
      ext i; fin_cases i
      · simp [f, hp0]; field_simp; ring
      · simp [f, hpσ, hq1']; field_simp
    have hp1lt : p 1 < 1 := by
      rw [hpσ]; nlinarith
    have hfr : p ∈ frontier K := by
      rcases hcase with h1 | ⟨-, -, hf⟩ | h1 | h1
      · linarith
      · exact hf
      · rw [h1, vRI_one] at hp1pos; exact absurd hp1pos (lt_irrefl 0)
      · rw [h1, vLI_one] at hp1pos; exact absurd hp1pos (lt_irrefl 0)
    have hpN := (h11 K hT hK).2.2 p hfr hp1pos hp1lt
    apply hpN
    refine mem_iUnion₂.2 ⟨t, ⟨ht0.le, htθ.le⟩, ?_⟩
    rw [mem_wedgeS_iff hθ1 hθπ, wallAz_coord, wallBz_coord, hp0, hpσ]
    have e1 : (f0 + σ * (q 0 - f0) - q 0) * s2 + (σ * h - h) * c2 =
        (1 - σ) * ((f0 - xR) * s2) := by rw [hxR]; field_simp; ring
    have e2 : -((f0 + σ * (q 0 - f0) - q 0) * s1) + (σ * h - h) * c1 =
        (1 - σ) * ((xL - f0) * s1) := by rw [hxL]; field_simp; ring
    rw [← hqdef, ← hhdef, e1, e2]
    constructor
    · exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hs2)
    · exact mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hs1)
  -- Step 2: the triangle lies in `K`
  rw [mem_wedgeS_iff hθ1 hθπ] at hz
  obtain ⟨hA, hB⟩ := hz
  have hsum := sin_mul_sub_cornerH θ K z t
  rw [← hhdef] at hsum
  set A := wallAz θ K z t
  set B := wallBz θ K z t
  have hAc : A = (z 0 - q 0) * s2 + (z 1 - h) * c2 := wallAz_coord θ K z t
  have hBc : B = -((z 0 - q 0) * s1) + (z 1 - h) * c1 := wallBz_coord θ K z t
  have hRK := hfloor xR hLR.le le_rfl
  have hLK := hfloor xL le_rfl hLR.le
  have hmem := convex_three_mem hcv hqK hRK hLK (c₁ := z 1 / h)
    (c₂ := -(s2 * B) / (sin θ * h)) (c₃ := -(s1 * A) / (sin θ * h)) (by positivity)
    (div_nonneg (by nlinarith) (by positivity)) (div_nonneg (by nlinarith) (by positivity))
    (by field_simp; linear_combination hsum)
  have hzeq : z = (z 1 / h) • q + (-(s2 * B) / (sin θ * h)) • (!₂[xR, 0] : ℝ²) +
      (-(s1 * A) / (sin θ * h)) • (!₂[xL, 0] : ℝ²) := by
    ext i; fin_cases i
    · show z 0 = z 1 / h * q 0 + -(s2 * B) / (sin θ * h) * xR + -(s1 * A) / (sin θ * h) * xL
      rw [hxR, hxL, hAc, hBc]
      exact tri_combo_zero hs1.ne' hs2.ne' hq0.ne' hs.ne' hsin
    · show z 1 = z 1 / h * q 1 + -(s2 * B) / (sin θ * h) * 0 + -(s1 * A) / (sin θ * h) * 0
      rw [hq1', mul_zero, mul_zero, add_zero, add_zero, div_mul_cancel₀ _ hq0.ne']
  rw [hzeq]; exact hmem

end AngledSofa.Obtuse.PatternI
