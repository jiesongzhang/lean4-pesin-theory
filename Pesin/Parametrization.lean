module

public import Pesin.FastGraph

/-!
# Geometry of the local parametrization

Projection recovers the parameter exactly. With the product norm the
graph parametrization preserves distances. Its derivative at the center
is the horizontal inclusion when the vertical derivative vanishes.
-/

@[expose] public section
open Metric

namespace Pesin

variable {S V : Type} [NormedAddCommGroup S] [NormedAddCommGroup V]
    [NormedSpace ℝ S] [NormedSpace ℝ V]
    {F : ℕ → S × V → S × V} {z : ℕ → S × V} {g : ℝ} {h : S → V}

/-- The disk parametrization in the original coordinates at time zero. -/
def disk (z₀ : S × V) (h : S → V) (s : S) : S × V := z₀ + (s, h s)

namespace FastGraph

variable (G : FastGraph F z g h)
include G

theorem disk_zero : disk (z 0) h 0 = z 0 := by simp [disk, G.zero]

/-- On the closed ball the image is exactly the set of all points tracking
the center at the prescribed rate. -/
theorem image_disk : disk (z 0) h '' closedBall 0 1 = tube F z g := by
  ext x
  let u := x - z 0
  have hx : x = z 0 + (u.1,u.2) := (add_sub_cancel (z 0) x).symm
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact (G.graph s (h s)).mpr ⟨by simpa using hs, rfl⟩
  · intro hmem
    rw [hx] at hmem
    obtain ⟨hs,ht⟩ := (G.graph _ _).mp hmem
    refine ⟨u.1, by simpa using hs, ?_⟩
    exact (congrArg (fun v => z 0 + (u.1,v)) ht.symm).trans hx.symm

theorem disk_dist {s t : S} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    dist (disk (z 0) h s) (disk (z 0) h t) = dist s t := by
  obtain ⟨_, _, hq, H⟩ := G.slope
  rw [disk, disk, dist_add_left, Prod.dist_eq]
  exact max_eq_left ((H s hs t ht).trans (mul_le_of_le_one_left dist_nonneg hq.le))

theorem disk_regular : ContDiffOn ℝ 1 (disk (z 0) h) (ball 0 1) :=
  contDiffOn_const.add (contDiffOn_id.prodMk G.regular)

omit G in
/-- The derivative identifies the tangent space without any choice of basis. -/
theorem disk_tangent (z₀ : S × V) (ht : HasStrictFDerivAt h (0 : S →L[ℝ] V) 0) :
    HasStrictFDerivAt (disk z₀ h) (ContinuousLinearMap.inl ℝ S V) 0 :=
  ((hasStrictFDerivAt_id (𝕜 := ℝ) (0 : S)).prodMk ht).const_add z₀

end FastGraph

/-- The fast set selects compatible orbits in successive charts. -/
theorem tube_forward {X : Type*} [MetricSpace X] {F : ℕ → X → X} {z : ℕ → X}
    {x : X} (hx : x ∈ tube F z g) {m : ℕ}
    {k : ℝ} (hk : k ≤ g) (hg : 0 ≤ g) :
    path F x m ∈ tube (fun n => F (m+n)) (fun n => z (m+n)) k := by
  intro n
  have he (j : ℕ) : path (fun n => F (m+n)) (path F x m) j = path F x (m+j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [path, ih, Nat.add_succ, path]
  rw [he]
  refine (hx _).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_neg, mul_neg, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)
    |>.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) hg)
end Pesin
