import Std

/-!
Quantitative loss for a restriction to coordinate sections.

The carrier of log volumes may be any ordered additive group. The diagram
records the hypotheses that are supplied by Euclidean geometry in the paper.
Neither the comparison of the two maxima nor a bound for either is a field.
-/

namespace CoordinateEntropy.Defect

/-- Only the indicated order, addition and subtraction rules are needed. -/
class Scale (W : Type) [LE W] [Add W] [Sub W] [OfNat W 0] : Prop where
  refl (a : W) : a ≤ a
  trans {a b c : W} : a ≤ b → b ≤ c → a ≤ c
  antisymm {a b : W} : a ≤ b → b ≤ a → a = b
  total (a b : W) : a ≤ b ∨ b ≤ a
  assoc (a b c : W) : (a + b) + c = a + (b + c)
  comm (a b : W) : a + b = b + a
  zeroAdd (a : W) : 0 + a = a
  shift (a b c : W) : a + c ≤ b + c ↔ a ≤ b
  subAdd (a b : W) : a - b + b = a

variable {W B L X : Type} [LE W] [Add W] [Sub W] [OfNat W 0] [Scale W]
open Scale

/-- An attained maximum. The domain need not itself be finite. -/
def Peak {A : Type} (f : A → W) (m : W) : Prop :=
  (∀ a, f a ≤ m) ∧ ∃ a, f a = m

/-- A nonempty finite enumeration suffices to attain the maximum. -/
theorem finitePeak (f : B → W) (bs : List B) (b : B)
    (all : ∀ i, i ∈ bs) : ∃ m, Peak f m := by
  have aux (xs : List B) : ∃ j, f b ≤ f j ∧ ∀ i ∈ xs, f i ≤ f j := by
    induction xs with
    | nil => exact ⟨b, refl _, by simp⟩
    | cons h t ih =>
      obtain ⟨j, base, tail⟩ := ih
      rcases total (f h) (f j) with hj | jh
      · refine ⟨j, base, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · exact hj
        · exact tail _ mem
      · refine ⟨h, trans base jh, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · exact refl _
        · exact trans (tail _ mem) jh
  obtain ⟨j, _, bound⟩ := aux bs
  exact ⟨f j, fun i => bound i (all i), j, rfl⟩

theorem diff (a b c : W) : a - b ≤ c ↔ a ≤ c + b := by
  rw [← shift (a - b) c b, subAdd]

theorem addMono {a b c d : W} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by
  apply trans ((shift _ _ c).mpr h)
  rw [comm b c, comm b d]
  exact (shift _ _ _).mpr k

theorem exchange (a b c d : W) : a + b + (c + d) = a + c + (b + d) := by
  rw [assoc a b, ← assoc b, comm b c, assoc c, ← assoc a]

/-- Difference comparison without negative scalars. -/
theorem gapLe {a b c d : W} : a - b ≤ c - d ↔ a + d ≤ c + b := by
  rw [diff, ← shift a (c - d + b) d, assoc, comm b d, ← assoc, subAdd]

theorem gapShift (a b k : W) : (a + k) - (b + k) = a - b := by
  apply antisymm
  · apply gapLe.mpr
    rw [assoc a k b, comm k b]
    exact refl _
  · apply gapLe.mpr
    rw [assoc a k b, comm k b]
    exact refl _

/-- Sum with multiplicities in a given enumeration. -/
def tally (f : B → W) : List B → W
  | [] => 0
  | i :: is => f i + tally f is

theorem tallyMono {f g : B → W} (h : ∀ i, f i ≤ g i) (is : List B) :
    tally f is ≤ tally g is := by
  induction is with
  | nil => exact refl _
  | cons i is ih => exact addMono (h i) ih

theorem tallyAdd (f g : B → W) (is : List B) :
    tally (fun i => f i + g i) is = tally f is + tally g is := by
  induction is with
  | nil => simp only [tally, zeroAdd]
  | cons i is ih =>
    simp only [tally, ih]
    exact exchange _ _ _ _

/-- Unit cost repeated a natural number of times. -/
def times (a : W) : Nat → W
  | 0 => 0
  | n+1 => a + times a n

theorem timesMono {a b : W} (h : a ≤ b) (n : Nat) :
    times a n ≤ times b n := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact addMono h ih

theorem timesAdd (a : W) (n r : Nat) :
    times a (n + r) = times a n + times a r := by
  induction n with
  | zero => simp only [Nat.zero_add, times, zeroAdd]
  | succ n ih => rw [Nat.succ_add, times, ih, times, assoc]

theorem timesTally (a : W) (r : B → Nat) (is : List B) :
    times a (tally r is) = tally (fun i => times a (r i)) is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [tally, timesAdd, ih]

variable [DecidableRel (α := W) (· ≤ ·)]

/-- Contribution of one block to the intercept at a fixed price. -/
def rebate (a p : W) (n : Nat) : W :=
  if a ≤ p then times a n - times p n else 0

/-- Each partially filled block costs at least its supporting affine charge. -/
theorem blockSupport (a p : W) {n r : Nat} (hr : r ≤ n) :
    rebate a p n + times p r ≤ times a r := by
  unfold rebate
  split
  next h =>
    have rel : times a n - times p n ≤ times a r - times p r := by
      apply gapLe.mpr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
      rw [timesAdd, timesAdd, assoc, comm (times a k), ← assoc, ← assoc]
      exact addMono (refl _) (timesMono h k)
    apply trans (addMono rel (refl _))
    rw [subAdd]
    exact refl _
  next h =>
    rw [zeroAdd]
    exact timesMono ((total a p).resolve_left h) _

/-- For block slopes `a i` and capacities `n i`, the intercept at slope
`a j` is the sum of the negative parts of `(a i - a j) * n i`. -/
def intercept (bs : List B) (a : B → W) (n : B → Nat) (j : B) : W :=
  tally (fun i => rebate (a i) (a j) (n i)) bs

/-- Supporting-line form of optimal filling, independent of block order. -/
theorem allocation (bs : List B) (a : B → W) (n r : B → Nat)
    (bound : ∀ i, r i ≤ n i) (j : B) :
    intercept bs a n j + times (a j) (tally r bs) ≤
      tally (fun i => times (a i) (r i)) bs := by
  unfold intercept
  rw [timesTally, ← tallyAdd]
  exact tallyMono (fun i => blockSupport _ _ (bound i)) bs

/-- The domain `X` of both polygons may include nonintegral ranks. The type
`L` represents lattice points in the unrestricted plot, with ranks embedded
in `X` by `atRank`. The cost of rank `x` at slope `a j` is `charge j x`. -/
structure Diagram (W X L B : Type) [LE W] [Add W] [Sub W] [OfNat W 0]
    [DecidableRel (α := W) (· ≤ ·)] where
  blocks : List B
  first : B
  complete : ∀ i, i ∈ blocks
  a : B → W
  n : B → Nat
  C : X → W
  P : X → W
  beta : B → W
  charge : B → X → W
  atRank : Nat → X
  rank : L → Nat
  w : L → W
  integral : ∀ j l, charge j (atRank (rank l)) = times (a j) (rank l)
  supportsC : ∀ j x, intercept blocks a n j + charge j x ≤ C x
  coversC : ∀ x, ∃ j, intercept blocks a n j + charge j x = C x
  supportsP : ∀ j x, beta j + charge j x ≤ P x
  below : ∀ l, P (atRank (rank l)) ≤ w l
  touches : ∀ j, ∃ l, beta j + charge j (atRank (rank l)) = w l

namespace Diagram

variable (d : Diagram W X L B)

def vertical (x : X) := d.C x - d.P x

def dual (j : B) := intercept d.blocks d.a d.n j - d.beta j

/-- On each closed coordinate face the corresponding dual gap bounds
the vertical gap, including at the endpoints. -/
theorem faceBound (j : B) (x : X)
    (h : intercept d.blocks d.a d.n j + d.charge j x = d.C x) :
    d.vertical x ≤ d.dual j := by
  unfold vertical dual
  rw [← h, ← gapShift _ (d.beta j) (d.charge j x)]
  apply gapLe.mpr
  exact addMono (refl _) (d.supportsP j x)

/-- A rank attaining the unrestricted intercept has vertical gap at
least the corresponding dual gap. -/
theorem dualWitness (j : B) : ∃ x, d.dual j ≤ d.vertical x := by
  obtain ⟨l, h⟩ := d.touches j
  let x := d.atRank (d.rank l)
  refine ⟨x, ?_⟩
  unfold vertical dual
  rw [← gapShift _ (d.beta j) (d.charge j x)]
  apply gapLe.mpr
  apply addMono (d.supportsC j x)
  rw [h]
  exact d.below l

/-- Equality of attained maxima without any compactness hypothesis on `X`. -/
theorem maximumIdentity : ∃ m, Peak d.vertical m ∧ Peak d.dual m := by
  obtain ⟨m, hm⟩ := finitePeak d.dual d.blocks d.first d.complete
  have bound (x : X) : d.vertical x ≤ m := by
    obtain ⟨j, h⟩ := d.coversC x
    exact trans (d.faceBound j x h) (hm.1 j)
  obtain ⟨j, hj⟩ := hm.2
  obtain ⟨x, hx⟩ := d.dualWitness j
  rw [hj] at hx
  exact ⟨m, ⟨bound, x, antisymm (bound x) hx⟩, hm⟩

end Diagram

/-- `V i` indexes all sublattice choices in quotient `i`. For saturated input, saturate the
projected images in each quotient. `lift` is the common translation of both heights
under taking the full preimage. `project` is the rank identity and the
volume contraction inequality for the induced filtration. -/
structure Blocks (d : Diagram W X L B) where
  V : B → Type
  r : ∀ i, V i → Nat
  cost : ∀ i, V i → W
  eps : B → W
  capacity : ∀ i v, r i v ≤ d.n i
  peak : ∀ i, Peak (fun v => times (d.a i) (r i v) - cost i v) (eps i)
  origin : ∀ i, ∃ v, r i v = 0 ∧ cost i v = 0
  lift : ∀ i v, ∃ l k,
    intercept d.blocks d.a d.n i + d.charge i (d.atRank (d.rank l)) =
      times (d.a i) (r i v) + k ∧ d.w l = cost i v + k
  project : ∀ l, ∃ v : ∀ i, V i,
    d.rank l = tally (fun i => r i (v i)) d.blocks ∧
    tally (fun i => cost i (v i)) d.blocks ≤ d.w l

namespace Blocks

variable {d : Diagram W X L B} (b : Blocks d)

/-- Every quotient competes already at its own price. -/
theorem lower (i : B) : b.eps i ≤ d.dual i := by
  obtain ⟨v, hv⟩ := (b.peak i).2
  obtain ⟨l, k, hk, hl⟩ := b.lift i v
  let x := d.atRank (d.rank l)
  unfold Diagram.dual
  change times (d.a i) (b.r i v) - b.cost i v = b.eps i at hv
  rw [← hv, ← gapShift _ (b.cost i v) k, ← gapShift _ (d.beta i) (d.charge i x),
      ← hk, ← hl]
  apply gapLe.mpr
  exact addMono (refl _) (trans (d.supportsP i x) (d.below l))

/-- The bound actually holds at every unrestricted plot point. -/
theorem plotBound (j : B) (l : L) :
    intercept d.blocks d.a d.n j + d.charge j (d.atRank (d.rank l)) ≤
      tally b.eps d.blocks + d.w l := by
  obtain ⟨v, hr, hw⟩ := b.project l
  rw [d.integral, hr]
  apply trans (allocation d.blocks d.a d.n (fun i => b.r i (v i))
      (fun i => b.capacity i (v i)) j)
  apply trans _ (addMono (refl _) hw)
  rw [← tallyAdd]
  exact tallyMono (fun i => (diff _ _ _).mp ((b.peak i).1 (v i))) _

/-- Upper bound at every block price. -/
theorem upper (j : B) : d.dual j ≤ tally b.eps d.blocks := by
  obtain ⟨l, hl⟩ := d.touches j
  apply (diff _ _ _).mpr
  apply (shift _ _ (d.charge j (d.atRank (d.rank l)))).mp
  rw [assoc, hl]
  exact b.plotBound j l

/-- The largest quotient defect is at most the common maximum gap,
which in turn is at most the sum of all quotient defects. -/
theorem quantitative :
    ∃ e m, Peak b.eps e ∧ Peak d.vertical m ∧ Peak d.dual m ∧
      e ≤ m ∧ m ≤ tally b.eps d.blocks := by
  obtain ⟨e, he⟩ := finitePeak b.eps d.blocks d.first d.complete
  obtain ⟨m, hv, hp⟩ := d.maximumIdentity
  obtain ⟨i, hi⟩ := he.2
  obtain ⟨j, hj⟩ := hp.2
  refine ⟨e, m, he, hv, hp, ?_, ?_⟩
  · rw [← hi]
    exact trans (b.lower i) (hp.1 i)
  · rw [← hj]
    exact b.upper j

/-- All block defects are nonnegative, by the zero sublattice. -/
theorem nonnegative (i : B) : 0 ≤ b.eps i := by
  obtain ⟨v, hr, hw⟩ := b.origin i
  have h := (diff _ _ _).mp ((b.peak i).1 v)
  rw [hr, hw, times, comm, zeroAdd] at h
  exact h

/-- Block semistability in the lower-polygon convention. -/
def Semistable : Prop :=
  ∀ i v, times (d.a i) (b.r i v) ≤ b.cost i v

theorem zeroCriterion : b.Semistable ↔ ∀ i, b.eps i = 0 := by
  constructor
  · intro h i
    apply antisymm _ (b.nonnegative i)
    obtain ⟨v, hv⟩ := (b.peak i).2
    rw [← hv]
    apply (diff _ _ _).mpr
    rw [zeroAdd]
    exact h i v
  · intro h i v
    have H := (diff _ _ _).mp ((b.peak i).1 v)
    rw [h, zeroAdd] at H
    exact H

/-- The difficult direction of recovery is obtained from the quantitative
bound. The opposite polygon comparison is given separately by restriction. -/
theorem semistableCriterion : b.Semistable ↔ ∀ x, d.C x ≤ d.P x := by
  constructor
  · intro h x
    have vanish := b.zeroCriterion.mp h
    have sumZero (is : List B) : tally b.eps is = 0 := by
      induction is with
      | nil => rfl
      | cons i is ih => rw [tally, vanish, ih, zeroAdd]
    obtain ⟨j, hj⟩ := d.coversC x
    have H := (diff _ _ _).mp (trans (d.faceBound j x hj) (b.upper j))
    rw [sumZero, zeroAdd] at H
    exact H
  · intro h i v
    obtain ⟨x, hx⟩ := d.dualWitness i
    have bound : d.vertical x ≤ 0 := by
      apply (diff _ _ _).mpr
      rw [zeroAdd]
      exact h x
    have H := (diff _ _ _).mp (trans ((b.peak i).1 v) (trans (b.lower i) (trans hx bound)))
    rw [zeroAdd] at H
    exact H

theorem recovery (comparison : ∀ x, d.P x ≤ d.C x) :
    (∀ x, d.C x = d.P x) ↔ b.Semistable := by
  rw [b.semistableCriterion]
  constructor
  · intro equality x
    rw [equality]
    exact refl _
  · intro bound x
    exact antisymm (bound x) (comparison x)

end Blocks
end CoordinateEntropy.Defect
