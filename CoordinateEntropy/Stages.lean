import CoordinateEntropy.Polygon

/-!
Recognition of a single proper stage, without assuming that any other stage
is coordinate. The two sets of secants are the slopes of segments joining
the proposed point to points below and above it in the inclusion order.
-/
namespace CoordinateEntropy.Stages
open Std CoordinateEntropy.Polygon

variable {L R X W : Type} [LE R] [LE W] (m : Plot L R X W)

/-- At the candidate, intersection lands in its lower interval and
saturated sum in its upper interval. -/
structure Absorption (a : L) : Prop where
  lower : ∀ b, m.meet a (m.meet a b) = m.meet a b
  upper : ∀ b, m.meet a (m.join a b) = a

def UniqueAt (p : R) (a : L) : Prop :=
  ∀ b, m.cost p b ≤ m.cost p a → b = a

variable [IsLinearOrder W] {a : L} {p : R}

/-- Testing just comparable competitors suffices for weak optimality. -/
theorem weakLocal (h : Absorption m a) : Best m p a ↔
    (∀ b, m.meet a b = b → m.cost p a ≤ m.cost p b) ∧
    (∀ b, m.meet a b = a → m.cost p a ≤ m.cost p b) := by
  constructor
  · intro best
    exact ⟨fun b _ => best b, fun b _ => best b⟩
  · rintro ⟨down, up⟩ b
    exact le_trans (down _ (h.lower b)) (m.uncross p a b (up _ (h.upper b)))

/-- An incomparable competitor defeating or tying the candidate forces
one in its lower interval unless its upper interval already fails. -/
theorem strictLocal (h : Absorption m a) : UniqueAt m p a ↔
    (∀ b, m.meet a b = b → m.cost p b ≤ m.cost p a → b = a) ∧
    (∀ b, m.meet a b = a → m.cost p b ≤ m.cost p a → b = a) := by
  constructor
  · intro u
    exact ⟨fun b _ => u b, fun b _ => u b⟩
  · rintro ⟨down, up⟩ b hb
    have hj : m.cost p a ≤ m.cost p (m.join a b) := by
      rcases le_total (a := m.cost p a) (b := m.cost p (m.join a b)) with k | k
      · exact k
      · rw [up _ (h.upper b) k]
        exact le_refl _
    exact up b (down _ (h.lower b) (le_trans (m.uncross p a b hj) hb)) hb

theorem exposed_iff : Exposed m a ↔ ∃ q, UniqueAt m q a := by
  constructor
  · rintro ⟨q, best, ranks⟩
    exact ⟨q, fun _ k => exposed_unique m best ranks (fun c => le_trans k (best c))⟩
  · rintro ⟨q, u⟩
    refine ⟨q, ?_, fun b hb => congrArg m.rk (u b (hb a))⟩
    intro b
    rcases le_total (a := m.cost q a) (b := m.cost q b) with h | h
    · exact h
    · rw [u b h]
      exact le_refl _

/-- At proper inclusions the secant price is the unique crossing.
`last` is the largest incoming secant and `first` the smallest outgoing
one. No condition is imposed on the secant at incomparable objects. -/
structure Secants (a : L) extends Absorption m a where
  slope : L → R
  last : R
  first : R
  below : ∀ b, m.meet a b = b → b ≠ a → ∀ q,
    (m.cost q a ≤ m.cost q b ↔ slope b ≤ q) ∧
    (m.cost q b ≤ m.cost q a ↔ q ≤ slope b)
  above : ∀ b, m.meet a b = a → b ≠ a → ∀ q,
    (m.cost q a ≤ m.cost q b ↔ q ≤ slope b) ∧
    (m.cost q b ≤ m.cost q a ↔ slope b ≤ q)
  downBound : ∀ b, m.meet a b = b → b ≠ a → slope b ≤ last
  upBound : ∀ b, m.meet a b = a → b ≠ a → first ≤ slope b
  downTouch : ∃ b, m.meet a b = b ∧ b ≠ a ∧ last = slope b
  upTouch : ∃ b, m.meet a b = a ∧ b ≠ a ∧ first = slope b

variable [IsLinearOrder R] {m} (s : Secants m a)

include s in
theorem closedInterval : Best m p a ↔ s.last ≤ p ∧ p ≤ s.first := by
  rw [weakLocal m s.toAbsorption]
  constructor
  · rintro ⟨down, up⟩
    obtain ⟨b, hb, nb, eb⟩ := s.downTouch
    obtain ⟨c, hc, nc, ec⟩ := s.upTouch
    rw [eb, ec]
    exact ⟨(s.below b hb nb p).1.mp (down b hb), (s.above c hc nc p).1.mp (up c hc)⟩
  · rintro ⟨lo, hi⟩
    constructor
    · intro b hb
      by_cases nb : b = a
      · rw [nb]
        exact le_refl _
      · exact (s.below b hb nb p).1.mpr (le_trans (s.downBound b hb nb) lo)
    · intro c hc
      by_cases nc : c = a
      · rw [nc]
        exact le_refl _
      · exact (s.above c hc nc p).1.mpr (le_trans hi (s.upBound c hc nc))

include s in
theorem openInterval : UniqueAt m p a ↔ (¬p ≤ s.last) ∧ (¬s.first ≤ p) := by
  rw [strictLocal m s.toAbsorption]
  constructor
  · rintro ⟨down, up⟩
    obtain ⟨b, hb, nb, eb⟩ := s.downTouch
    obtain ⟨c, hc, nc, ec⟩ := s.upTouch
    rw [eb, ec]
    exact ⟨fun h => nb (down b hb ((s.below b hb nb p).2.mpr h)),
           fun h => nc (up c hc ((s.above c hc nc p).2.mpr h))⟩
  · rintro ⟨lo, hi⟩
    constructor
    · intro b hb h
      exact Classical.byContradiction fun nb =>
        lo (le_trans ((s.below b hb nb p).2.mp h) (s.downBound b hb nb))
    · intro c hc h
      exact Classical.byContradiction fun nc =>
        hi (le_trans (s.upBound c hc nc) ((s.above c hc nc p).2.mp h))

/-- Over a dense price order, exposure is equivalent to strict slope separation. -/
theorem oneStage (dense : ∀ x y : R, ¬y ≤ x → ∃ z, (¬z ≤ x) ∧ (¬y ≤ z)) :
    Exposed m a ↔ ¬s.first ≤ s.last := by
  rw [exposed_iff]
  constructor
  · rintro ⟨q, h⟩ k
    obtain ⟨lo, hi⟩ := (openInterval s).mp h
    exact hi (le_trans k (le_of_not_ge lo))
  · intro h
    obtain ⟨q,hq⟩ := dense s.last s.first h
    exact ⟨q, (openInterval s).mpr hq⟩

end CoordinateEntropy.Stages
