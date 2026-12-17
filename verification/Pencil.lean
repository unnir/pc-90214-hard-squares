import PathLemma

/-!
# From a transfer on an open path to the common eigenvector

Row z n has n + 1 sites. Its nested pairs are indexed by the last bit.
The empty path is handled separately by empty_path. All the recursions
below use zero on illegal words.
-/
namespace HardSquare.Layer

variable {K : Type} [Field K]
abbrev Row (z : K) (n : ℕ) := (path z n).E

/-- Prepend a zero. -/
def pad (z : K) : (n : ℕ) → Row z n →ₗ[K] Row z (n+1)
  | 0 => ((LinearMap.inl K K K).comp (LinearMap.fst K K K)).prod
         ((LinearMap.inl K K K).comp (LinearMap.snd K K K))
  | n+1 => (pad z n).prodMap (pad z n)

/-- Extend on the left by either bit compatible with the path. -/
def extend (z : K) : (n : ℕ) → Row z n →ₗ[K] Row z (n+1)
  | 0 => ((LinearMap.fst K K K).prod (LinearMap.fst K K K)).prod
         ((LinearMap.inl K K K).comp (LinearMap.snd K K K))
  | n+1 => (extend z n).prodMap (extend z n)

/-- Open-path hard-square matrix. For an output ending in zero,
    both last input bits are summed with weights 1 and z.
    If the output ends in one, the input ends in zero and the
    preceding output site is projected onto its zero slice. -/
def transfer (z : K) : (n : ℕ) → Row z n →ₗ[K] Row z n
  | 0 => (sigma z).prod (LinearMap.fst K K K)
  | n+1 => ((transfer z n).comp (sigma z)).prod
            ((path z n).op.P.comp ((transfer z n).comp (LinearMap.fst K _ _)))

def left (z : K) (n : ℕ) (x : Row z n) : Row z (n+2) :=
  pad z (n+1) (extend z n (transfer z n x))

variable {z μ : K}

theorem pad_up (n : ℕ) (x : Row z (n+1)) :
    pad z (n+1) x = (pad z n x.1, pad z n x.2) := rfl
theorem extend_up (n : ℕ) (x : Row z (n+1)) :
    extend z (n+1) x = (extend z n x.1, extend z n x.2) := rfl
theorem transfer_up (n : ℕ) (x : Row z (n+1)) :
    transfer z (n+1) x =
      (transfer z n (x.1 + z • x.2), (path z n).op.P (transfer z n x.1)) := rfl

theorem pad_injective (z : K) (n : ℕ) : Function.Injective (pad z n) := by
  induction n with
  | zero =>
    intro x y he
    exact Prod.ext (congrArg (fun u => u.1.1) he) (congrArg (fun u => u.2.1) he)
  | succ n ih =>
    intro x y he
    rw [pad_up, pad_up] at he
    exact Prod.ext (ih (congrArg Prod.fst he)) (ih (congrArg Prod.snd he))

theorem pad_last (n : ℕ) (x : Row z n) :
    pad z n ((path z n).op.P x) = (path z (n+1)).op.P (pad z n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (pad z n x.1, pad z n 0) = (pad z n x.1, 0)
    rw [map_zero]

theorem extend_last (n : ℕ) (x : Row z n) :
    extend z n ((path z n).op.P x) = (path z (n+1)).op.P (extend z n x) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (extend z n x.1, extend z n 0) = (extend z n x.1, 0)
    rw [map_zero]

theorem pad_legal (n : ℕ) (x : Row z n)
    (h : pad z n x ∈ (path z (n+1)).op.D) : x ∈ (path z n).op.D := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have e : (path z (n+1)).op.P (pad z n x.2) - pad z n x.2 = 0 := h.2
    rw [← pad_last, sub_eq_zero] at e
    refine ⟨⟨ih x.1 h.1.1, ih x.2 h.1.2⟩, ?_⟩
    exact sub_eq_zero.mpr (pad_injective z n e)

/-- The suffix calculation in Lemma 2, using the transfer itself.
    After the initial zero is stripped off, the remaining four slices
    are L x, M x, C x and 0, in that order. -/
theorem shifted (n : ℕ) (x : Row z n) :
    extend z (n+1) (transfer z (n+1) (pad z n x)) =
      ((path z n).op.F x, (path z n).op.I x) := by
  induction n with
  | zero =>
    let a := x.1 + z*x.2
    let b := a + z*(0 + z * 0)
    change (((b,b),(a,(0:K))), ((x.1 + z*0,x.1 + z*0),((0:K),0))) =
      ((one z).F x, (one z).I x)
    have h₀ (y : K × K) :
        ((one z).F y, (one z).I y) =
          (((y.1+z*y.2,y.1+z*y.2),(y.1+z*y.2,0)), ((y.1,y.1),(0,0))) := by
      rw [F_apply, I_apply, one_L, one_M, one_C]
      rfl
    exact Eq.trans (b := (((a,a),(a,0)), ((x.1,x.1),((0:K),0))))
      (by simp [b]) (h₀ x).symm
  | succ n ih =>
    change (extend z (n+1) (transfer z (n+1) (pad z n x.1 + z • pad z n x.2)),
      extend z (n+1) ((path z (n+1)).op.P (transfer z (n+1) (pad z n x.1)))) = _
    rw [← map_smul, ← map_add, ih, extend_last, ih]
    have h₁ (T : Layer K (Row z n)) (y : Row z n × Row z n) :
        ((T.F (y.1 + z • y.2),T.I (y.1 + z • y.2)),(T.F y.1, (0 : Row z n × Row z n))) =
        ((T.up z).F y, (T.up z).I y) := by
      rw [F_apply (T.up z), I_apply (T.up z), up_L, up_M, up_C]
      rfl
    exact h₁ (path z n).op x

theorem pad_pinned (n : ℕ) (x : Row z n) :
    pad z (n+2) (pinned z x) = pinned z (pad z n x) := by
  change ((pad z n ((-z) • x), pad z n 0), (pad z n x, pad z n 0)) = _
  rw [map_smul, map_zero]
  rfl

theorem no_pencil_succ (hz : z ≠ 0) (hp : 1+z ≠ 0) (hm : μ ≠ 0) (n : ℕ)
    (a : Row z (n+1)) (hd : a ∈ (path z (n+1)).op.D)
    (h : left z (n+1) a = μ • pinned z a) : a = 0 := by
  let t := extend z (n+1) (transfer z (n+1) a)
  have he : pad z (n+2) t = μ • pinned z a := h
  have he₁ : pad z n t.2.1 = μ • a := congrArg (fun y => y.2.1) he
  let v := μ⁻¹ • t.2.1
  have ev : pad z n v = a := by
    dsimp [v]
    rw [map_smul, he₁, inv_smul_smul₀ hm]
  rw [← ev] at hd h ⊢
  have hv := pad_legal n v hd
  unfold left at h
  rw [shifted, ← pad_pinned] at h
  have hmap := map_smul (pad z (n+2)) μ (pinned z v)
  have hh := h.trans hmap.symm
  have hzero := no_pinned hz hp n μ v hv (pad_injective z (n+2) hh)
  rw [hzero, map_zero]

private theorem ratio (hp : 1+z ≠ 0) (hm : μ ≠ 0) {a : K}
    (h : μ * (-z * a) = μ * a) : a = 0 := by
  have h₁ := mul_left_cancel₀ hm h
  have h₂ : (1+z) * a = 0 := by
    rw [neg_mul] at h₁
    rw [add_mul, one_mul]
    exact eq_neg_iff_add_eq_zero.mp h₁.symm
  exact (mul_eq_zero.mp h₂).resolve_left hp

theorem empty_path (hp : 1+z ≠ 0) (hm : μ ≠ 0) (a : K)
    (h : ((a,0),(a,0)) = μ • pinned z a) : a = 0 := by
  have h₁ : a = μ * (-z * a) := congrArg (fun y => y.1.1) h
  have h₂ : a = μ * a := congrArg (fun y => y.2.1) h
  exact ratio hp hm (h₁.symm.trans h₂)

/-- Nonempty paths of every length. Here m = n+1 in the paper. -/
theorem no_pencil (hz : z ≠ 0) (hp : 1+z ≠ 0) (hm : μ ≠ 0) (n : ℕ)
    (a : Row z n) (hd : a ∈ (path z n).op.D)
    (h : left z n a = μ • pinned z a) : a = 0 := by
  cases n with
  | succ n => exact no_pencil_succ hz hp hm n a hd h
  | zero =>
    have he : (0 : K) = μ * a.2 := congrArg (fun y => y.2.1.2) h
    have e := (mul_eq_zero.mp he.symm).resolve_left hm
    have h₁ : a.1 + z * a.2 = μ * (-z * a.1) := congrArg (fun y => y.1.1.1) h
    have h₂ : a.1 = μ * a.1 := congrArg (fun y => y.2.1.1) h
    rw [e, mul_zero, add_zero] at h₁
    exact Prod.ext (ratio hp hm (h₁.symm.trans h₂)) e

#print axioms empty_path
#print axioms no_pencil

end HardSquare.Layer
