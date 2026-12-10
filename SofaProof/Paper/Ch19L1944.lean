import SofaProof.Paper.Ch19L1944Cyc
import SofaProof.Obtuse.PatternI.S1948Integ

/-!
# Lemma 19.4.4: wall crossings and winding

For `0 < r ≤ u < θ` the cycle
`C_α[r, u] = [X_α(r), q(r)] · q|[r,u] · [q(u), X_α(u)] · [X_α(u), X_α(r)]` (`cycA`) closes the
corner path along the inner `α`-walls at both ends and the floor. The winding number is the one
of `Ch19L1944Cyc.lean`: the total change of a continuous lift of the angle of `p − z`, divided by
`2π`.

* `wind_cycA_ae` (**Lemma 19.4.4**, first part): for almost every `z` above the floor, the
  winding number of `C_α[r, u]` about `z` is the number of exits from `W(t)` through the
  `α`-wall minus the number of entries through that wall during `(r, u)` (`exitsA`,
  `entriesA`, both finite).
* `exists_wedge_of_wind_coreCyc_pos` (**Lemma 19.4.4**, second part): if `q₂(u) ≥ 0`, positive
  winding about `z` of the core closed at cuts `r, u` (`coreCyc`) implies `z ∈ W(t)` for some
  `t ∈ [r, u]`.

The proof follows the paper: the angle of `z − p` is measured in the rotating frame
`(u_α(t), v_α(t))`, the floor segment is replaced by the floor path `t ↦ X_α(t)`, and crossings
of the negative vertical ray are counted (`angleVar_ray`). They occur only on the corner path,
at `A_z = 0` with `μ < 0`, where `B_z = sμ < 0` by (19.10). Closing along the `β`-wall adds the
triangle `q(u) → X_β(u) → X_α(u) → q(u)` (`wind_coreCyc_eq`), whose winding is positive only
on `W(u)` (`mem_wedge_of_wind_tri_pos`).

The statements assume `π/2 < θ < π` (the obtuse range of Chapter 19) and a regular cap
(`IsRegularCapI`), which give the derivative `A_z' = sF + μ` on `(0, θ)`.
-/

noncomputable section

namespace AngledSofa.Wind

open Real Set Sofa Filter Topology Classical MeasureTheory
open scoped RealInnerProductSpace

theorem continuousOn_frame {ψ : ℝ → ℝ} {g : ℝ → ℝ²} {s : Set ℝ} (hψ : ContinuousOn ψ s)
    (hg : ContinuousOn g s) : ContinuousOn (fun t => frame (ψ t) (g t)) s := by
  have e : (fun t => frame (ψ t) (g t)) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![⟪g t, u (ψ t)⟫, ⟪g t, v (ψ t)⟫] := by
    funext t; ext i; fin_cases i <;> rfl
  rw [e]
  have hu : ContinuousOn (fun t => u (ψ t)) s := by
    have : Continuous u := by
      have : u = fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![cos x, sin x] := by
        funext x; ext i; fin_cases i <;> simp [u]
      rw [this]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    exact this.comp_continuousOn hψ
  have hv : ContinuousOn (fun t => v (ψ t)) s := by
    have : Continuous v := by
      have : v = fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-sin x, cos x] := by
        funext x; ext i; fin_cases i <;> simp [v]
      rw [this]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    exact this.comp_continuousOn hψ
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn
    (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact hg.inner hu
  · exact hg.inner hv

/-- The variation along an arc in a rotating frame: the angle of `z − γ` measured from `ψ`, plus
the rotation of the frame. -/
theorem Arc.var_eq_frame {c : Arc} (hc : c.Good) {z : ℝ²} (hz : z ∉ c.img) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc c.a c.b)) :
    c.var z = angleVar (fun t => frame (ψ t) (z - c.γ t)) c.a c.b + (ψ c.b - ψ c.a) := by
  have h0 := Arc.sub_ne_zero_of_notMem hz
  obtain ⟨φ, hφ⟩ := exists_argLift hc.le (c.cont_sub hc z) h0
  have h1 := hφ.neg.frame hψ
  have e : (fun t => frame (ψ t) (-(c.γ t - z))) = fun t => frame (ψ t) (z - c.γ t) := by
    funext t; rw [neg_sub]
  rw [e] at h1
  have h0' : ∀ t ∈ Icc c.a c.b, frame (ψ t) (z - c.γ t) ≠ 0 := fun t ht h =>
    h0 t ht (by rw [frame_eq_zero] at h; rw [← neg_sub, h, neg_zero])
  rw [Arc.var, angleVar_eq hc.le h0 hφ, angleVar_eq hc.le h0' h1]
  ring

theorem frame_decomp (ψ : ℝ) (w : ℝ²) : w = frame ψ w 0 • u ψ + frame ψ w 1 • v ψ :=
  decomp_u_v ψ w

end AngledSofa.Wind

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa Filter Topology Classical MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Wind
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-! ## The cycle `C_α[r, u]` -/

/-- The closed cycle `C_α[r, u] = [X_α(r), q(r)] · q|[r,u] · [q(u), X_α(u)] · [X_α(u), X_α(r)]`
of Lemma 19.4.4: the corner path closed along the inner `α`-walls at both ends and the floor. -/
def cycA (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : Fin 4 → Arc :=
  ![Arc.seg (footAl θ K r) (innerC θ K r), ⟨innerC θ K, r, u⟩,
    Arc.seg (innerC θ K u) (footAl θ K u), Arc.seg (footAl θ K u) (footAl θ K r)]

theorem cycA_closed (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : IsClosedCyc (cycA θ K r u) := by
  intro i; fin_cases i <;> simp [cycA, finRotate_apply, Arc.first, Arc.last, Arc.seg]

theorem cycA_good (hK : IsCapI θ K) {r u : ℝ} (hru : r ≤ u) : AllGood (cycA θ K r u) := by
  intro i; fin_cases i
  · exact Arc.seg_good _ _
  · exact ⟨hru, (continuous_innerC_of hK).continuousOn⟩
  · exact Arc.seg_good _ _
  · exact Arc.seg_good _ _

/-- Exits from the wedge `W(t)` through the `α`-wall during `(r, u)`: times `t` at which `z` lies
on the `α`-wall strictly below the corner (`A_z(t) = 0`, `B_z(t) < 0`), lies in `W(s)` for all
`s < t` near `t`, and lies strictly on the positive side of the `α`-wall for all `s > t` near
`t`. -/
def exitsA (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (r u : ℝ) : Set ℝ :=
  {t ∈ Ioo r u | wallAz θ K z t = 0 ∧ wallBz θ K z t < 0 ∧
    (∀ᶠ s in 𝓝[<] t, z ∈ wedgeS θ K s) ∧ ∀ᶠ s in 𝓝[>] t, 0 < wallAz θ K z s}

/-- Entries into the wedge `W(t)` through the `α`-wall during `(r, u)` (the time reversal of
`exitsA`). -/
def entriesA (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (r u : ℝ) : Set ℝ :=
  {t ∈ Ioo r u | wallAz θ K z t = 0 ∧ wallBz θ K z t < 0 ∧
    (∀ᶠ s in 𝓝[<] t, 0 < wallAz θ K z s) ∧ ∀ᶠ s in 𝓝[>] t, z ∈ wedgeS θ K s}

/-! ## Affine identities -/

theorem wallAz_lineMap (θ : ℝ) (K : Set ℝ²) (x y : ℝ²) (s t : ℝ) :
    wallAz θ K (x + s • (y - x)) t = wallAz θ K x t + s * (wallAz θ K y t - wallAz θ K x t) := by
  unfold wallAz
  rw [show x + s • (y - x) - innerC θ K t = (x - innerC θ K t) + s • ((y - innerC θ K t) -
    (x - innerC θ K t)) by module, inner_add_left, inner_smul_left, inner_sub_left
    (y - innerC θ K t)]
  simp

theorem frame_al_zero (θ : ℝ) (K : Set ℝ²) (z p : ℝ²) (t : ℝ) :
    frame (al θ t) (z - p) 0 = wallAz θ K z t - wallAz θ K p t := by
  rw [frame_zero_coord]; unfold wallAz
  rw [← inner_sub_left]; congr 1; abel

theorem wallAz_innerC (θ : ℝ) (K : Set ℝ²) (t : ℝ) : wallAz θ K (innerC θ K t) t = 0 := by
  simp [wallAz]

/-- A segment on the `α`-wall at time `t`, seen from a point off that wall, has the variation
of `argR` in the frame at time `t`. -/
theorem var_seg_wall {x y z : ℝ²} {t : ℝ} (hx : wallAz θ K x t = 0) (hy : wallAz θ K y t = 0)
    (hz : wallAz θ K z t ≠ 0) :
    z ∉ (Arc.seg x y).img ∧ (Arc.seg x y).var z =
      argR (frame (al θ t) (z - y)) - argR (frame (al θ t) (z - x)) := by
  have hp : ∀ s : ℝ, frame (al θ t) (z - (x + s • (y - x))) 0 = wallAz θ K z t := by
    intro s; rw [frame_al_zero θ K, wallAz_lineMap, hx, hy]; ring
  have hnot : z ∉ (Arc.seg x y).img := by
    rintro ⟨s, -, hs⟩
    have := hp s
    simp only [Arc.seg] at hs
    rw [hs, sub_self] at this
    exact hz (by rw [← this]; simp [frame])
  refine ⟨hnot, ?_⟩
  rw [Arc.var_eq_frame (Arc.seg_good x y) hnot (ψ := fun _ => al θ t) continuousOn_const,
    sub_self, add_zero]
  change angleVar (fun s => frame (al θ t) (z - (Arc.seg x y).γ s)) 0 1 = _
  have hc : ContinuousOn (fun s => frame (al θ t) (z - (Arc.seg x y).γ s)) (Icc 0 1) :=
    continuousOn_frame continuousOn_const
      (continuousOn_const.sub (Arc.seg_good x y).cont)
  rw [angleVar_noCross' (f := fun s => frame (al θ t) (z - (Arc.seg x y).γ s)) zero_le_one hc
    ?_ ?_]
  · simp [Arc.seg]
  · intro s _ h
    have := hp s
    simp only [Arc.seg] at h
    exact hz (by rw [← this, h]; rfl)
  · intro s _ h
    exact absurd (by rw [← hp s]; exact h) hz


theorem continuousOn_footAl (hK : IsCapI θ K) {s : Set ℝ} (hs : ∀ t ∈ s, sin (θ - t) ≠ 0) :
    ContinuousOn (footAl θ K) s := by
  have hv : Continuous fun t => v (al θ t) := by
    have : (fun t => v (al θ t)) = fun t => !₂[-cos (θ - t), sin (θ - t)] := funext (v_al θ)
    rw [this]
    have e : (fun t : ℝ => (!₂[-cos (θ - t), sin (θ - t)] : ℝ²)) = fun t =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-cos (θ - t), sin (θ - t)] := by
      funext t; ext i; fin_cases i <;> rfl
    rw [e]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  unfold footAl
  have hc : ContinuousOn (fun t => cornerH θ K t / sin (θ - t)) s :=
    (continuous_cornerH_of hK).continuousOn.div (by fun_prop) hs
  exact (continuous_innerC_of hK).continuousOn.sub (hc.smul hv.continuousOn)

theorem sin_sub_pos_of {r u t : ℝ} (hθπ : θ < π) (hr : 0 < r) (hu : u < θ) (ht : t ∈ Icc r u) :
    0 < sin (θ - t) :=
  sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])

/-- **The floor segment.** Seen from a point above the floor, the floor segment
`[X_α(u), X_α(r)]` has the same variation as the floor path `t ↦ X_α(t)` run backward; in the
rotating frame of the `α`-wall this path never meets the negative vertical ray. -/
theorem var_floor (hK : IsCapI θ K) (hθπ : θ < π) {r u : ℝ} (hr : 0 < r) (hru : r ≤ u)
    (hu : u < θ) {z : ℝ²} (hz1 : 0 < z 1) :
    z ∉ (Arc.seg (footAl θ K u) (footAl θ K r)).img ∧
    (Arc.seg (footAl θ K u) (footAl θ K r)).var z =
      -(argR (frame (al θ u) (z - footAl θ K u)) - argR (frame (al θ r) (z - footAl θ K r)) +
        (al θ u - al θ r)) := by
  have hsin : ∀ t ∈ Icc r u, 0 < sin (θ - t) := fun t ht => sin_sub_pos_of hθπ hr hu ht
  have hf1 : ∀ t ∈ Icc r u, footAl θ K t 1 = 0 := fun t ht => footAl_one (hsin t ht).ne'
  have hr' : r ∈ Icc r u := ⟨le_rfl, hru⟩
  have hu' : u ∈ Icc r u := ⟨hru, le_rfl⟩
  have hseg : ∀ s : ℝ, (footAl θ K u + s • (footAl θ K r - footAl θ K u)) 1 = 0 := by
    intro s; simp [hf1 r hr', hf1 u hu']
  have hnot : z ∉ (Arc.seg (footAl θ K u) (footAl θ K r)).img := by
    rintro ⟨s, -, hs⟩
    have := hseg s
    simp only [Arc.seg] at hs
    rw [hs] at this; linarith
  refine ⟨hnot, ?_⟩
  rw [var_seg_of_slit]
  swap
  · intro s _
    rw [Complex.mem_slitPlane_iff]; right
    simp only [Wind.toC_im, PiLp.sub_apply, hseg s]; linarith
  -- the floor path
  set P : Arc := ⟨footAl θ K, r, u⟩
  have hPc : ContinuousOn (footAl θ K) (Icc r u) :=
    continuousOn_footAl hK fun t ht => (hsin t ht).ne'
  have hPg : P.Good := ⟨hru, hPc⟩
  have hPn : z ∉ P.img := by
    rintro ⟨t, ht, hs⟩
    have := hf1 t ht
    simp only [P] at hs
    rw [hs] at this; linarith
  have h1 : P.var z = Complex.arg (Wind.toC (footAl θ K u - z)) - Complex.arg (Wind.toC (footAl θ K r - z)) := by
    change angleVar (fun t => footAl θ K t - z) r u = _
    refine angleVar_of_slit hru (hPc.sub continuousOn_const) fun t ht => ?_
    rw [Complex.mem_slitPlane_iff]; right
    simp only [Wind.toC_im, PiLp.sub_apply, hf1 t ht]; linarith
  have h2 := Arc.var_eq_frame hPg hPn (ψ := al θ) (by unfold al; fun_prop)
  have h3 : angleVar (fun t => frame (al θ t) (z - P.γ t)) P.a P.b =
      argR (frame (al θ u) (z - footAl θ K u)) - argR (frame (al θ r) (z - footAl θ K r)) := by
    refine angleVar_noCross' (f := fun t => frame (al θ t) (z - footAl θ K t)) hru
      (continuousOn_frame (by unfold al; fun_prop) (continuousOn_const.sub hPc)) ?_ ?_
    · intro t ht h
      rw [frame_eq_zero, sub_eq_zero] at h
      have := hf1 t ht; rw [← h] at this; linarith
    · intro t ht h0
      have hd := frame_decomp (al θ t) (z - footAl θ K t)
      rw [h0, zero_smul, zero_add] at hd
      have hd1 := congrArg (fun w : ℝ² => w 1) hd
      simp only [PiLp.sub_apply, hf1 t ht, PiLp.smul_apply, smul_eq_mul, v_al] at hd1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hd1
      have hs := hsin t ht
      by_contra hneg; push Not at hneg
      nlinarith
  rw [h3] at h2
  linarith


/-! ## The corner path -/

/-- The rate `A_z'(t) = sF(t) + ⟪z − q(t), v_α(t)⟫` of (19.10). -/
def dA (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) : ℝ :=
  sin θ * armF θ K t + ⟪z - innerC θ K t, v (al θ t)⟫

/-- The corner path in the rotating frame of the `α`-wall: its coordinates are
`(A_z(t), ⟪z − q(t), v_α(t)⟫)`. -/
def cornerFr (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) : ℝ² := frame (al θ t) (z - innerC θ K t)

theorem cornerFr_zero (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    cornerFr θ K z t 0 = wallAz θ K z t := rfl

theorem cornerFr_one (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    cornerFr θ K z t 1 = ⟪z - innerC θ K t, v (al θ t)⟫ := rfl

/-- At a zero of `A_z`, `B_z = s μ` with `μ = ⟪z − q, v_α⟫` (19.10). -/
theorem wallBz_of_wallAz_zero {z : ℝ²} {t : ℝ} (hA : wallAz θ K z t = 0) :
    wallBz θ K z t = sin θ * ⟪z - innerC θ K t, v (al θ t)⟫ := by
  have h := wallBz_add_v_al θ K t ⟪z - innerC θ K t, v (al θ t)⟫
  rwa [← eq_add_v_al_of_wallAz hA] at h

/-- **The corner piece.** Under the genericity assumptions (all zeros of `A_z` on `[r, u]` are
interior and simple), the variation along the corner path is the frame rotation plus `2π` times
the signed count of crossings of the negative vertical ray in the rotating frame. -/
theorem var_corner (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r u : ℝ}
    (hr : 0 < r) (hru : r ≤ u) (hu : u < θ) {z : ℝ²}
    (hAr : wallAz θ K z r ≠ 0) (hAu : wallAz θ K z u ≠ 0)
    (hq : ∀ t ∈ Icc r u, innerC θ K t ≠ z)
    (hd0 : ∀ t ∈ Icc r u, wallAz θ K z t = 0 → dA θ K z t ≠ 0) :
    z ∉ (⟨innerC θ K, r, u⟩ : Arc).img ∧
    (rayCross (cornerFr θ K z) r u).Finite ∧
    (⟨innerC θ K, r, u⟩ : Arc).var z =
      argR (cornerFr θ K z u) - argR (cornerFr θ K z r) +
        2 * π * ∑ᶠ t ∈ rayCross (cornerFr θ K z) r u, (SignType.sign (dA θ K z t) : ℝ) +
        (al θ u - al θ r) := by
  set c : Arc := ⟨innerC θ K, r, u⟩
  have hcap := hK.isCap
  have hcg : c.Good := ⟨hru, (continuous_innerC_of hcap).continuousOn⟩
  have hn : z ∉ c.img := by
    rintro ⟨t, ht, h⟩; exact hq t ht h
  have hIoo : ∀ t ∈ Icc r u, wallAz θ K z t = 0 → t ∈ Ioo r u := by
    intro t ht h
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · rintro rfl; exact hAr h
    · rintro rfl; exact hAu h
  have hder : ∀ t ∈ Ioo r u, HasDerivAt (fun s => wallAz θ K z s) (dA θ K z t) t := fun t ht =>
    hasDerivAt_wallAz_reg hθ1 hθπ hK z ⟨hr.trans ht.1, ht.2.trans hu⟩
  have hfc : ContinuousOn (cornerFr θ K z) (Icc r u) :=
    continuousOn_frame (by unfold al; fun_prop)
      (continuousOn_const.sub (continuous_innerC_of hcap).continuousOn)
  have hzs : (zeroSet (fun s => wallAz θ K z s) r u).Finite := by
    refine zeroSet_finite (continuous_wallAz hθ1 hθπ hcap.isCompact hcap.nonempty z).continuousOn
      fun t ht => ⟨dA θ K z t, hder t (hIoo t ht.1 ht.2), hd0 t ht.1 ht.2⟩
  have hsub : rayCross (cornerFr θ K z) r u ⊆ zeroSet (fun s => wallAz θ K z s) r u :=
    fun t ht => ⟨ht.1, ht.2.1⟩
  have hfin := hzs.subset hsub
  refine ⟨hn, hfin, ?_⟩
  rw [Arc.var_eq_frame hcg hn (ψ := al θ) (by unfold al; fun_prop)]
  change angleVar (cornerFr θ K z) r u + _ = _
  rw [angleVar_ray (d := dA θ K z) hru hfc ?_ hfin ?_ ?_]
  · intro t ht h
    rw [cornerFr, frame_eq_zero, sub_eq_zero] at h
    exact hq t ht h.symm
  · exact fun t ht => hIoo t ht.1 ht.2.1
  · intro t ht
    exact ⟨hder t (hIoo t ht.1 ht.2.1), hd0 t ht.1 ht.2.1⟩


/-! ## Classifying the crossings -/

section Classify

set_option linter.unusedSectionVars false

variable (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r u : ℝ}
    (hr : 0 < r) (hu : u < θ) {z : ℝ²}
    (hAr : wallAz θ K z r ≠ 0) (hAu : wallAz θ K z u ≠ 0)
    (hd0 : ∀ t ∈ Icc r u, wallAz θ K z t = 0 → dA θ K z t ≠ 0)
include hθ1 hθπ hK hr hu hAr hAu hd0

theorem mem_Ioo_of_cross {t : ℝ} (ht : t ∈ rayCross (cornerFr θ K z) r u) : t ∈ Ioo r u := by
  refine ⟨lt_of_le_of_ne ht.1.1 ?_, lt_of_le_of_ne ht.1.2 ?_⟩
  · rintro rfl; exact hAr ht.2.1
  · rintro rfl; exact hAu ht.2.1

theorem hasDerivAt_of_cross {t : ℝ} (ht : t ∈ Ioo r u) :
    HasDerivAt (fun s => wallAz θ K z s) (dA θ K z t) t :=
  hasDerivAt_wallAz_reg hθ1 hθπ hK z ⟨hr.trans ht.1, ht.2.trans hu⟩

theorem exitsA_eq : exitsA θ K z r u = {t ∈ rayCross (cornerFr θ K z) r u | 0 < dA θ K z t} := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hBc := continuous_wallBz hθ1 hθπ hK.isCap.isCompact hK.isCap.nonempty z
  ext t; constructor
  · rintro ⟨ht, hA, hB, -, hR⟩
    rw [wallBz_of_wallAz_zero hA] at hB
    have hμ : ⟪z - innerC θ K t, v (al θ t)⟫ < 0 := by
      by_contra h; push Not at h; nlinarith
    refine ⟨⟨Ioo_subset_Icc_self ht, hA, hμ⟩, ?_⟩
    rcases (hd0 t (Ioo_subset_Icc_self ht) hA).lt_or_gt with hneg | hpos
    · have h1 := ev_right_lt' (hasDerivAt_of_cross hθ1 hθπ hK hr hu hAr hAu hd0 ht) hneg
      obtain ⟨s, hs1, hs2⟩ := (h1.and hR).exists
      rw [hA] at hs1; linarith
    · exact hpos
  · rintro ⟨hc, hpos⟩
    have ht := mem_Ioo_of_cross hθ1 hθπ hK hr hu hAr hAu hd0 hc
    have hA : wallAz θ K z t = 0 := hc.2.1
    have hB : wallBz θ K z t < 0 := by
      rw [wallBz_of_wallAz_zero hA]
      exact mul_neg_of_pos_of_neg hs hc.2.2
    have hder := hasDerivAt_of_cross hθ1 hθπ hK hr hu hAr hAu hd0 ht
    refine ⟨ht, hA, hB, ?_, ?_⟩
    · have hBev : ∀ᶠ s in 𝓝[<] t, wallBz θ K z s < 0 :=
        (hBc.continuousAt.eventually (gt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
      filter_upwards [ev_left_lt' hder hpos, hBev] with s h1 h2
      rw [mem_wedgeS_iff hθ1 hθπ]
      exact ⟨by rw [hA] at h1; exact h1, h2⟩
    · filter_upwards [ev_right_gt' hder hpos] with s h1
      rw [hA] at h1; exact h1

theorem entriesA_eq :
    entriesA θ K z r u = {t ∈ rayCross (cornerFr θ K z) r u | dA θ K z t < 0} := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hBc := continuous_wallBz hθ1 hθπ hK.isCap.isCompact hK.isCap.nonempty z
  ext t; constructor
  · rintro ⟨ht, hA, hB, hL, -⟩
    rw [wallBz_of_wallAz_zero hA] at hB
    have hμ : ⟪z - innerC θ K t, v (al θ t)⟫ < 0 := by
      by_contra h; push Not at h; nlinarith
    refine ⟨⟨Ioo_subset_Icc_self ht, hA, hμ⟩, ?_⟩
    rcases (hd0 t (Ioo_subset_Icc_self ht) hA).lt_or_gt with hneg | hpos
    · exact hneg
    · have h1 := ev_left_lt' (hasDerivAt_of_cross hθ1 hθπ hK hr hu hAr hAu hd0 ht) hpos
      obtain ⟨s, hs1, hs2⟩ := (h1.and hL).exists
      rw [hA] at hs1; linarith
  · rintro ⟨hc, hneg⟩
    have ht := mem_Ioo_of_cross hθ1 hθπ hK hr hu hAr hAu hd0 hc
    have hA : wallAz θ K z t = 0 := hc.2.1
    have hB : wallBz θ K z t < 0 := by
      rw [wallBz_of_wallAz_zero hA]
      exact mul_neg_of_pos_of_neg hs hc.2.2
    have hder := hasDerivAt_of_cross hθ1 hθπ hK hr hu hAr hAu hd0 ht
    refine ⟨ht, hA, hB, ?_, ?_⟩
    · filter_upwards [ev_left_gt' hder hneg] with s h1
      rw [hA] at h1; exact h1
    · have hBev : ∀ᶠ s in 𝓝[>] t, wallBz θ K z s < 0 :=
        (hBc.continuousAt.eventually (gt_mem_nhds hB)).filter_mono nhdsWithin_le_nhds
      filter_upwards [ev_right_lt' hder hneg, hBev] with s h1 h2
      rw [mem_wedgeS_iff hθ1 hθπ]
      exact ⟨by rw [hA] at h1; exact h1, h2⟩

/-- The signed count of crossings is the number of exits minus the number of entries. -/
theorem sum_sign_cross (hfin : (rayCross (cornerFr θ K z) r u).Finite) :
    (exitsA θ K z r u).Finite ∧ (entriesA θ K z r u).Finite ∧
    ∑ᶠ t ∈ rayCross (cornerFr θ K z) r u, (SignType.sign (dA θ K z t) : ℝ) =
      ((exitsA θ K z r u).ncard : ℝ) - (entriesA θ K z r u).ncard := by
  rw [exitsA_eq hθ1 hθπ hK hr hu hAr hAu hd0, entriesA_eq hθ1 hθπ hK hr hu hAr hAu hd0]
  set R := rayCross (cornerFr θ K z) r u
  have hE : {t ∈ R | 0 < dA θ K z t}.Finite := hfin.subset fun t ht => ht.1
  have hN : {t ∈ R | dA θ K z t < 0}.Finite := hfin.subset fun t ht => ht.1
  refine ⟨hE, hN, ?_⟩
  have hU : R = {t ∈ R | 0 < dA θ K z t} ∪ {t ∈ R | dA θ K z t < 0} := by
    ext t; constructor
    · intro ht
      rcases (hd0 t ht.1 ht.2.1).lt_or_gt with h | h
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl ⟨ht, h⟩
    · rintro (h | h) <;> exact h.1
  have hD : Disjoint {t ∈ R | 0 < dA θ K z t} {t ∈ R | dA θ K z t < 0} :=
    Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.2]
  have hcard : ∀ S : Set ℝ, S.Finite → ∑ᶠ t ∈ S, (1 : ℝ) = S.ncard := by
    intro S hS
    rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, Set.ncard_eq_toFinset_card S hS]
    simp
  conv_lhs => rw [hU]
  rw [finsum_mem_union hD hE hN,
    finsum_mem_congr rfl (fun t ht => by rw [sign_pos ht.2]; rfl : ∀ t ∈ {t ∈ R | 0 < dA θ K z t},
      (SignType.sign (dA θ K z t) : ℝ) = 1),
    finsum_mem_congr rfl (fun t ht => by rw [sign_neg ht.2]; rfl : ∀ t ∈ {t ∈ R | dA θ K z t < 0},
      (SignType.sign (dA θ K z t) : ℝ) = -1),
    hcard _ hE, finsum_mem_neg_distrib _ hN, hcard _ hN]
  ring

end Classify


/-! ## Lemma 19.4.4 -/

/-- **Lemma 19.4.4, first part, for a generic point.** Let `π/2 < θ < π`, `K` a regular cap and
`0 < r ≤ u < θ`. Let `z` lie above the floor, off the `α`-walls at times `r` and `u`, off the
corner path, and such that every zero of `A_z` in `[r, u]` is simple. Then the exits from and
entries into `W(t)` through the `α`-wall during `(r, u)` are finite, and the winding number of
`C_α[r, u]` about `z` is the number of exits minus the number of entries. -/
theorem wind_cycA_of_generic (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) (hu : u < θ) {z : ℝ²} (hz1 : 0 < z 1)
    (hAr : wallAz θ K z r ≠ 0) (hAu : wallAz θ K z u ≠ 0)
    (hq : ∀ t ∈ Icc r u, innerC θ K t ≠ z)
    (hd0 : ∀ t ∈ Icc r u, wallAz θ K z t = 0 → dA θ K z t ≠ 0) :
    (exitsA θ K z r u).Finite ∧ (entriesA θ K z r u).Finite ∧
    wind (cycA θ K r u) z = ((exitsA θ K z r u).ncard : ℝ) - (entriesA θ K z r u).ncard := by
  obtain ⟨n0, v0⟩ := var_seg_wall (x := footAl θ K r) (y := innerC θ K r)
    (wallAz_footAl θ K r) (wallAz_innerC θ K r) hAr
  obtain ⟨n1, hfin, v1⟩ := var_corner hθ1 hθπ hK hr hru hu hAr hAu hq hd0
  obtain ⟨n2, v2⟩ := var_seg_wall (x := innerC θ K u) (y := footAl θ K u)
    (wallAz_innerC θ K u) (wallAz_footAl θ K u) hAu
  obtain ⟨n3, v3⟩ := var_floor hK.isCap hθπ hr hru hu hz1
  obtain ⟨hE, hN, hS⟩ := sum_sign_cross hθ1 hθπ hK hr hu hAr hAu hd0 hfin
  refine ⟨hE, hN, ?_⟩
  have hz : z ∉ supp (cycA θ K r u) := by
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact n0 hi
    · exact n1 hi
    · exact n2 hi
    · exact n3 hi
  rw [wind_of_notMem hz, Fin.sum_univ_four]
  change ((Arc.seg (footAl θ K r) (innerC θ K r)).var z + (⟨innerC θ K, r, u⟩ : Arc).var z +
    (Arc.seg (innerC θ K u) (footAl θ K u)).var z +
    (Arc.seg (footAl θ K u) (footAl θ K r)).var z) / (2 * π) = _
  rw [v0, v1, v2, v3, hS]
  simp only [cornerFr]
  field_simp
  ring


/-- The exceptional null set of Lemma 19.4.4: the `α`-wall lines at the two cut times, the image
of the corner path, and the image of the envelope `μ = −sF` under `Φ(t, μ) = q(t) + μ v_α(t)`. -/
def excA (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : Set ℝ² :=
  {z | wallAz θ K z r = 0} ∪ {z | wallAz θ K z u = 0} ∪
    fanA θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = 0} ∪
    fanA θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = -(sin θ * armFc θ K (p 0))}

theorem volume_excA (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) (r u : ℝ) :
    volume (excA θ K r u) = 0 := by
  have hA : ∀ g : ℝ → ℝ, Measurable g →
      volume (fanA θ K '' {p : ℝ² | p 0 ∈ Ioo 0 θ ∧ p 1 = g (p 0)}) = 0 := fun g hg =>
    volume_image_graph_eq_zero measurableSet_Ioo hg fun p hp =>
      (hasFDerivAt_fanA hθ1 hθπ hK hp).differentiableAt
  exact measure_union_null (measure_union_null (measure_union_null (volume_wallAz_zero θ K r)
    (volume_wallAz_zero θ K u)) (hA (fun _ => 0) measurable_const))
    (hA (fun t => -(sin θ * armFc θ K t))
      (measurable_const.mul (continuous_armFc hθ1 hθπ hK).measurable).neg)

theorem generic_of_notMem_excA {r u : ℝ} (hr : 0 < r) (hu : u < θ) {z : ℝ²}
    (hz : z ∉ excA θ K r u) :
    wallAz θ K z r ≠ 0 ∧ wallAz θ K z u ≠ 0 ∧ (∀ t ∈ Icc r u, innerC θ K t ≠ z) ∧
      ∀ t ∈ Icc r u, wallAz θ K z t = 0 → dA θ K z t ≠ 0 := by
  simp only [excA, mem_union, mem_ofPred_eq, not_or] at hz
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hz
  refine ⟨h1, h2, fun t ht he => h3 ⟨!₂[t, 0], ⟨⟨hr.trans_le ht.1, ht.2.trans_lt hu⟩, by simp⟩, ?_⟩,
    fun t ht hA hd => h4 ⟨!₂[t, ⟪z - innerC θ K t, v (al θ t)⟫], ⟨⟨hr.trans_le ht.1,
      ht.2.trans_lt hu⟩, ?_⟩, ?_⟩⟩
  · simp [fanA, he]
  · show ⟪z - innerC θ K t, v (al θ t)⟫ = -(sin θ * armFc θ K t)
    rw [armFc_eq ⟨hr.le.trans ht.1, (ht.2.trans_lt hu).le⟩]
    unfold dA at hd; linarith
  · show innerC θ K t + ⟪z - innerC θ K t, v (al θ t)⟫ • v (al θ t) = z
    exact (eq_add_v_al_of_wallAz hA).symm

/-- **Lemma 19.4.4 (wall crossings and winding), first part.** Let `π/2 < θ < π`, `K` a regular
cap and `0 < r ≤ u < θ`. For almost every `z` above the floor, the exits from and entries into
`W(t)` through the `α`-wall during `(r, u)` are finite in number, and the winding number of
`C_α[r, u]` about `z` is the number of exits minus the number of entries. -/
theorem wind_cycA_ae (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K)
    {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) (hu : u < θ) :
    ∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 →
      (exitsA θ K z r u).Finite ∧ (entriesA θ K z r u).Finite ∧
      wind (cycA θ K r u) z = ((exitsA θ K z r u).ncard : ℝ) - (entriesA θ K z r u).ncard := by
  filter_upwards [compl_mem_ae_iff.2 (volume_excA hθ1 hθπ hK r u)] with z hz hz1
  obtain ⟨h1, h2, h3, h4⟩ := generic_of_notMem_excA hr hu hz
  exact wind_cycA_of_generic hθ1 hθπ hK hr hru hu hz1 h1 h2 h3 h4


/-! ## Closing along the `β`-wall -/

/-- The core closed at cuts `r, u`: `q|[r,u] · [q(u), X_β(u)] · [X_β(u), X_α(r)] · [X_α(r), q(r)]`
(the curve `Γ_core` of Section 19.2 at the cuts `(r, u)`). -/
def coreCyc (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : Fin 4 → Arc :=
  ![⟨innerC θ K, r, u⟩, Arc.seg (innerC θ K u) (footBe θ K u),
    Arc.seg (footBe θ K u) (footAl θ K r), Arc.seg (footAl θ K r) (innerC θ K r)]

theorem coreCyc_closed (θ : ℝ) (K : Set ℝ²) (r u : ℝ) : IsClosedCyc (coreCyc θ K r u) := by
  intro i; fin_cases i <;> simp [coreCyc, finRotate_apply, Arc.first, Arc.last, Arc.seg]

theorem coreCyc_good (hK : IsCapI θ K) {r u : ℝ} (hru : r ≤ u) : AllGood (coreCyc θ K r u) := by
  intro i; fin_cases i
  · exact ⟨hru, (continuous_innerC_of hK).continuousOn⟩
  · exact Arc.seg_good _ _
  · exact Arc.seg_good _ _
  · exact Arc.seg_good _ _

/-- A floor segment seen from a point above the floor. -/
theorem var_floor_seg {x y z : ℝ²} (hx : x 1 = 0) (hy : y 1 = 0) (hz1 : 0 < z 1) :
    z ∉ (Arc.seg x y).img ∧
    (Arc.seg x y).var z = Complex.arg (Wind.toC (y - z)) - Complex.arg (Wind.toC (x - z)) := by
  have hseg : ∀ s : ℝ, (x + s • (y - x)) 1 = 0 := by intro s; simp [hx, hy]
  refine ⟨?_, var_seg_of_slit fun s _ => ?_⟩
  · rintro ⟨s, -, hs⟩
    have := hseg s
    simp only [Arc.seg] at hs
    rw [hs] at this; linarith
  · rw [Complex.mem_slitPlane_iff]; right
    simp only [Wind.toC_im, PiLp.sub_apply, hseg s]; linarith

/-- A segment on the `β`-wall at time `t`, seen from a point off that wall, avoids the point. -/
theorem notMem_seg_wallB {x y z : ℝ²} {t : ℝ} (hx : wallBz θ K x t = 0) (hy : wallBz θ K y t = 0)
    (hz : wallBz θ K z t ≠ 0) : z ∉ (Arc.seg x y).img := by
  rintro ⟨s, -, hs⟩
  simp only [Arc.seg] at hs
  apply hz
  rw [← hs]
  unfold wallBz at hx hy ⊢
  rw [show x + s • (y - x) - innerC θ K t = (x - innerC θ K t) + s • ((y - innerC θ K t) -
    (x - innerC θ K t)) by module, inner_add_left, inner_smul_left, inner_sub_left
    (y - innerC θ K t), hx, hy]
  simp

theorem wallBz_innerC (θ : ℝ) (K : Set ℝ²) (t : ℝ) : wallBz θ K (innerC θ K t) t = 0 := by
  simp [wallBz]

/-- **Closing along the `β`-wall.** Away from the walls at time `u` and the corner path, the core
closed at `r, u` winds as `C_α[r, u]` plus the triangle `q(u) → X_β(u) → X_α(u) → q(u)`. -/
theorem wind_coreCyc_eq (hθπ : θ < π) {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) (hu : u < θ) {z : ℝ²} (hz1 : 0 < z 1)
    (hAr : wallAz θ K z r ≠ 0) (hAu : wallAz θ K z u ≠ 0) (hBu : wallBz θ K z u ≠ 0)
    (hq : ∀ t ∈ Icc r u, innerC θ K t ≠ z) :
    wind (coreCyc θ K r u) z = wind (cycA θ K r u) z +
      wind (tri (innerC θ K u) (footBe θ K u) (footAl θ K u)) z := by
  have hsr : 0 < sin (θ - r) := sin_sub_pos_of hθπ hr hu ⟨le_rfl, hru⟩
  have hsu : 0 < sin (θ - u) := sin_sub_pos_of hθπ hr hu ⟨hru, le_rfl⟩
  have hsu' : 0 < sin u := sin_pos_of_pos_of_lt_pi (hr.trans_le hru) (by linarith)
  have fr := footAl_one (θ := θ) (K := K) hsr.ne'
  have fu := footAl_one (θ := θ) (K := K) hsu.ne'
  have bu := footBe_one (θ := θ) (K := K) hsu'.ne'
  obtain ⟨n0, v0⟩ := var_seg_wall (x := footAl θ K r) (y := innerC θ K r)
    (wallAz_footAl θ K r) (wallAz_innerC θ K r) hAr
  have n1 : z ∉ (⟨innerC θ K, r, u⟩ : Arc).img := by rintro ⟨t, ht, h⟩; exact hq t ht h
  obtain ⟨n2, -⟩ := var_seg_wall (x := innerC θ K u) (y := footAl θ K u)
    (wallAz_innerC θ K u) (wallAz_footAl θ K u) hAu
  obtain ⟨n3, v3⟩ := var_floor_seg fu fr hz1
  have n4 : z ∉ (Arc.seg (innerC θ K u) (footBe θ K u)).img :=
    notMem_seg_wallB (wallBz_innerC θ K u) (wallBz_footBe θ K u) hBu
  obtain ⟨n5, v5⟩ := var_floor_seg bu fu hz1
  obtain ⟨n6, v6⟩ := var_floor_seg bu fr hz1
  have n7 : z ∉ (Arc.seg (footAl θ K u) (innerC θ K u)).img := by
    rw [seg_img_symm]; exact n2
  have v7 := var_seg_symm n2
  have hzC : z ∉ supp (coreCyc θ K r u) := by
    intro h; obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact n1 hi
    · exact n4 hi
    · exact n6 hi
    · exact n0 hi
  have hzA : z ∉ supp (cycA θ K r u) := by
    intro h; obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact n0 hi
    · exact n1 hi
    · exact n2 hi
    · exact n3 hi
  have hzT : z ∉ supp (tri (innerC θ K u) (footBe θ K u) (footAl θ K u)) := by
    intro h; obtain ⟨i, hi⟩ := mem_iUnion.1 h
    fin_cases i
    · exact n4 hi
    · exact n5 hi
    · exact n7 hi
  rw [wind_of_notMem hzC, wind_of_notMem hzA, wind_of_notMem hzT, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_three]
  change ((⟨innerC θ K, r, u⟩ : Arc).var z + (Arc.seg (innerC θ K u) (footBe θ K u)).var z +
    (Arc.seg (footBe θ K u) (footAl θ K r)).var z +
    (Arc.seg (footAl θ K r) (innerC θ K r)).var z) / (2 * π) =
    ((Arc.seg (footAl θ K r) (innerC θ K r)).var z + (⟨innerC θ K, r, u⟩ : Arc).var z +
    (Arc.seg (innerC θ K u) (footAl θ K u)).var z +
    (Arc.seg (footAl θ K u) (footAl θ K r)).var z) / (2 * π) +
    ((Arc.seg (innerC θ K u) (footBe θ K u)).var z + (Arc.seg (footBe θ K u) (footAl θ K u)).var z +
    (Arc.seg (footAl θ K u) (innerC θ K u)).var z) / (2 * π)
  rw [v3, v5, v6, v7]
  field_simp
  ring

theorem cross_wall_a {Q z : ℝ²} {c ψ : ℝ} :
    Acute.cross (Q - c • v ψ - z) (Q - z) = -c * ⟪z - Q, u ψ⟫ := by
  simp only [Acute.cross, inner_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, v,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem cross_wall_b {Q z : ℝ²} {c ψ : ℝ} :
    Acute.cross (Q - z) (Q + c • v ψ - z) = -c * ⟪z - Q, u ψ⟫ := by
  simp only [Acute.cross, inner_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    u, v, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- A triangle has nonpositive winding about a point unless all three edges see the point on
their left. -/
theorem wind_tri_le_zero {x y w z : ℝ²}
    (h : Acute.cross (x - z) (y - z) ≤ 0 ∨ Acute.cross (y - z) (w - z) ≤ 0 ∨
      Acute.cross (w - z) (x - z) ≤ 0) : wind (tri x y w) z ≤ 0 := by
  by_cases hz : z ∈ supp (tri x y w)
  · rw [wind_of_mem hz]
  by_cases hge : 0 ≤ Acute.cross (x - z) (y - z) ∨ 0 ≤ Acute.cross (y - z) (w - z) ∨
      0 ≤ Acute.cross (w - z) (x - z)
  · rw [wind_tri_eq_zero hz h hge]
  · push Not at hge
    rw [wind_tri_eq_neg_one hz hge.1 hge.2.1 hge.2.2]; norm_num

/-- **The triangle closing at `u`** has positive winding only about points of `W(u)` (when
`q₂(u) ≥ 0`). -/
theorem mem_wedge_of_wind_tri_pos (hθ1 : π / 2 < θ) (hθπ : θ < π) {u : ℝ} (hu0 : 0 < u)
    (hu : u < θ) (hq2 : 0 ≤ cornerH θ K u) {z : ℝ²}
    (h : 0 < wind (tri (innerC θ K u) (footBe θ K u) (footAl θ K u)) z) :
    z ∈ wedgeS θ K u := by
  have hsu : 0 < sin (θ - u) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsu' : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 (by linarith)
  have hc1 : 0 ≤ cornerH θ K u / sin u := div_nonneg hq2 hsu'.le
  have hc2 : 0 ≤ cornerH θ K u / sin (θ - u) := div_nonneg hq2 hsu.le
  rw [mem_wedgeS_iff hθ1 hθπ]
  by_contra hW
  apply (not_lt.2 (wind_tri_le_zero ?_)) h
  rw [not_and_or, not_lt, not_lt] at hW
  rcases hW with hA | hB
  · right; right
    rw [footAl, cross_wall_a]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hA
  · left
    rw [footBe, cross_wall_b]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hB


/-- **Lemma 19.4.4 (wall crossings and winding), second part.** Let `π/2 < θ < π`, `K` a regular
cap and `0 < r ≤ u < θ` with `q₂(u) ≥ 0`. For almost every `z` above the floor, if the core
closed at the cuts `r, u` has positive winding number about `z`, then `z ∈ W(t)` for some
`t ∈ [r, u]`. -/
theorem exists_wedge_of_wind_coreCyc_pos (hθ1 : π / 2 < θ) (hθπ : θ < π)
    (hK : IsRegularCapI θ K) {r u : ℝ} (hr : 0 < r) (hru : r ≤ u) (hu : u < θ)
    (hq2 : 0 ≤ cornerH θ K u) :
    ∀ᵐ z ∂(volume : Measure ℝ²), 0 < z 1 → 0 < wind (coreCyc θ K r u) z →
      ∃ t ∈ Icc r u, z ∈ wedgeS θ K t := by
  filter_upwards [compl_mem_ae_iff.2 (volume_excA hθ1 hθπ hK r u),
    compl_mem_ae_iff.2 (volume_wallBz_zero θ K u)] with z hz hzB hz1 hw
  have hBu : wallBz θ K z u ≠ 0 := hzB
  obtain ⟨h1, h2, h3, h4⟩ := generic_of_notMem_excA hr hu hz
  obtain ⟨hE, -, hA⟩ := wind_cycA_of_generic hθ1 hθπ hK hr hru hu hz1 h1 h2 h3 h4
  rw [wind_coreCyc_eq hθπ hr hru hu hz1 h1 h2 hBu h3, hA] at hw
  rcases (exitsA θ K z r u).eq_empty_or_nonempty with he | ⟨t, ht⟩
  · rw [he, ncard_empty, Nat.cast_zero, zero_sub] at hw
    have hN : (0 : ℝ) ≤ (entriesA θ K z r u).ncard := Nat.cast_nonneg _
    exact ⟨u, ⟨hru, le_rfl⟩, mem_wedge_of_wind_tri_pos hθ1 hθπ (hr.trans_le hru) hu hq2
      (by linarith)⟩
  · obtain ⟨s, hs1, hs2⟩ := (ht.2.2.2.1.and (Ioo_mem_nhdsLT ht.1.1)).exists
    exact ⟨s, ⟨hs2.1.le, (hs2.2.trans ht.1.2).le⟩, hs1⟩

end AngledSofa.Obtuse.PatternI
