import Std

/-!
Comparison via supporting lines. L is the ambient class, V the view labels,
R the price type, X the abscissae and W the ordered ordinates.
No enumeration of all sublattices is required.
-/
namespace CoordinateEntropy.Polygon
open Std
variable {L V R X W : Type} [LE W] [Std.IsLinearOrder W]

/-- At each rank one representative of minimum weight suffices. -/
structure Plot (L R X W : Type) [LE R] [LE W] where
  rk : L → Nat
  loc : Nat → X
  weight : L → W
  cost : R → L → W
  height : R → X → L → W
  through : ∀ p a, height p (loc (rk a)) a = weight a
  compare : ∀ p x a b, height p x a ≤ height p x b ↔ cost p a ≤ cost p b
  pool : List L
  cover : ∀ a, ∃ b ∈ pool, rk b = rk a ∧ ∀ p, cost p b ≤ cost p a
  meet : L → L → L
  join : L → L → L
  meetLeft : ∀ a b, rk (meet a b) ≤ rk a
  meetRight : ∀ a b, rk (meet a b) ≤ rk b
  rigid : ∀ a b, rk a = rk (meet a b) → rk b = rk (meet a b) → a = b
  /-- Rearrangement of the submodular inequality, in order form. -/
  uncross : ∀ p a b, cost p a ≤ cost p (join a b) → cost p (meet a b) ≤ cost p b
  /-- Moving left strictly breaks a tie in favor of the smaller rank. -/
  tilt : ∀ p q a b, ¬p ≤ q → rk a < rk b → cost p a = cost p b → ¬cost q b ≤ cost q a
  /-- A strict comparison survives on a sufficiently small left neighborhood. -/
  stable : ∀ p a b, ¬cost p b ≤ cost p a →
    ∃ t, ¬p ≤ t ∧ ∀ q, t ≤ q → q ≤ p → ¬cost q b ≤ cost q a

variable [LE R] [Std.IsLinearOrder R] (m : Plot L R X W)

def Best (p : R) (a : L) : Prop := ∀ b, m.cost p a ≤ m.cost p b

def Exposed (a : L) : Prop :=
  ∃ p, Best m p a ∧ ∀ b, Best m p b → m.rk b = m.rk a

/-- A supporting line through the point, and no higher valid parallel
intercept at any slope. Applied to id, or to the map sending views to sections. -/
def Boundary {Y : Type} (f : Y → L) (x : X) (v : W) : Prop :=
  (∃ p, ∀ y, v ≤ m.height p x (f y)) ∧ (∀ p, ∃ y, m.height p x (f y) ≤ v)

omit [IsLinearOrder R] in
theorem meet_best {p : R} {a b : L} (ha : Best m p a) (hb : Best m p b) :
    Best m p (m.meet a b) :=
  fun c => le_trans (m.uncross p a b (ha _)) (hb c)

omit [IsLinearOrder R] in
theorem exposed_unique {p : R} {a : L} (ha : Best m p a)
    (hr : ∀ b, Best m p b → m.rk b = m.rk a) {b : L} (hb : Best m p b) : b = a := by
  have e := hr _ (meet_best m hb ha)
  exact m.rigid _ _ ((hr b hb).trans e.symm) e.symm

theorem finite_min (w : L → W) (a : L) (s : List L) :
    ∃ u, w u ≤ w a ∧ ∀ b ∈ s, w u ≤ w b := by
  induction s with
  | nil => exact ⟨a, le_refl _, by simp⟩
  | cons c s ih =>
    obtain ⟨u, h, k⟩ := ih
    rcases le_total (a := w u) (b := w c) with hc | hc
    · refine ⟨u, h, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hc
      · exact k _ hb
    · refine ⟨c, le_trans hc h, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_refl _
      · exact le_trans hc (k _ hb)

omit [IsLinearOrder W] [IsLinearOrder R] in
theorem least_rank {P : L → Prop} (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → m.rk a ≤ m.rk b := by
  suffices ∀ n : Nat, ∀ a, P a → m.rk a = n →
      ∃ c, P c ∧ ∀ b, P b → m.rk c ≤ m.rk b by
    obtain ⟨a,ha⟩ := h
    exact this _ a ha rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha he
    by_cases hmin : ∀ b, P b → m.rk a ≤ m.rk b
    · exact ⟨a,ha,hmin⟩
    · apply Classical.byContradiction
      intro hno
      apply hmin
      intro b hb
      by_cases hle : m.rk a ≤ m.rk b
      · exact hle
      · exact False.elim (hno (ih (m.rk b) (by omega) b hb rfl))

omit [IsLinearOrder W] in
/-- A single left neighborhood works for a finite collection of strict tests. -/
theorem neighborhood (left : ∀ p : R, ∃ t, ¬p ≤ t) (p : R) (a : L) (s : List L) :
    ∃ t, ¬p ≤ t ∧ ∀ q, t ≤ q → q ≤ p → ∀ b ∈ s,
      (¬m.cost p b ≤ m.cost p a) → ¬m.cost q b ≤ m.cost q a := by
  induction s with
  | nil =>
    obtain ⟨t,h⟩ := left p
    exact ⟨t,h,by simp⟩
  | cons b s ih =>
    obtain ⟨t,ht,hs⟩ := ih
    by_cases strict : ¬m.cost p b ≤ m.cost p a
    · obtain ⟨u,hu,hu'⟩ := m.stable _ _ _ strict
      have ex : ∃ v, ¬p ≤ v ∧ t ≤ v ∧ u ≤ v := by
        rcases le_total (a := t) (b := u) with e | e
        · exact ⟨u,hu,e,le_refl _⟩
        · exact ⟨t,ht,le_refl _,e⟩
      obtain ⟨v,hv,htv,huv⟩ := ex
      refine ⟨v,hv,?_⟩
      intro q hq hqp c hc h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hu' q (le_trans huv hq) hqp
      · exact hs q (le_trans htv hq) hqp _ hc h
    · refine ⟨t,ht,?_⟩
      intro q hq hqp c hc h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact False.elim (strict h)
      · exact hs q hq hqp _ hc h

theorem support_has_vertex (left : ∀ p : R, ∃ t, ¬p ≤ t) (start : L) (p : R) :
    ∃ a, Best m p a ∧ Exposed m a := by
  have existsBest : ∃ u, Best m p u := by
    obtain ⟨u,_,h⟩ := finite_min (m.cost p) start m.pool
    refine ⟨u,fun b => ?_⟩
    obtain ⟨c,hc,_,k⟩ := m.cover b
    exact le_trans (h c hc) (k p)
  obtain ⟨a,ha,hmin⟩ := least_rank m existsBest
  obtain ⟨q,hq,hn⟩ := neighborhood m left p a m.pool
  have test : ∀ b ∈ m.pool, m.cost q b ≤ m.cost q a → b = a := by
    intro b hb hba
    have old : m.cost p b ≤ m.cost p a :=
      Classical.byContradiction fun h => hn q (le_refl _) (le_of_not_ge hq) b hb h hba
    have best : Best m p b := fun c => le_trans old (ha c)
    have h₁ := hmin b best
    have h₂ : m.rk b ≤ m.rk a := by
      by_cases h : m.rk b ≤ m.rk a
      · exact h
      · exact False.elim (m.tilt p q a b hq (by omega) (le_antisymm (ha b) old) hba)
    have h₃ := hmin _ (meet_best m best ha)
    have h₄ := m.meetRight b a
    exact m.rigid b a (by omega) (by omega)
  refine ⟨a,ha,q,?_,?_⟩
  · intro b
    obtain ⟨c,hc,_,k⟩ := m.cover b
    rcases le_total (a := m.cost q a) (b := m.cost q c) with h | h
    · exact le_trans h (k q)
    · rw [← test c hc h]
      exact k q
  · intro b hb
    obtain ⟨c,hc,hr,k⟩ := m.cover b
    exact hr.symm.trans (congrArg m.rk (test c hc (le_trans (k q) (hb a))))


variable (f : V → L) {x : X} {v c : W}

omit [IsLinearOrder R] in
theorem restriction (hp : Boundary m id x v) (hc : Boundary m f x c) : v ≤ c := by
  obtain ⟨p,h⟩ := hp.1
  obtain ⟨b,hb⟩ := hc.2 p
  exact le_trans (h (f b)) hb

omit [IsLinearOrder R] in
theorem at_vertex {a : L} (ha : Exposed m a)
    (hp : Boundary m id (m.loc (m.rk a)) v) : v = m.weight a := by
  obtain ⟨p,h,_⟩ := ha
  obtain ⟨q,hq⟩ := hp.1
  obtain ⟨b,hb⟩ := hp.2 p
  have h₁ : v ≤ m.height q (m.loc (m.rk a)) a := hq a
  rw [m.through] at h₁
  apply le_antisymm h₁
  rw [← m.through p a]
  exact le_trans ((m.compare _ _ _ _).mpr (h b)) hb

omit [IsLinearOrder R] in
theorem vertex_contact {a : L} (ha : Exposed m a)
    (hp : Boundary m id (m.loc (m.rk a)) v)
    (hc : Boundary m f (m.loc (m.rk a)) c) :
    c = v ↔ ∃ j, f j = a := by
  have hw := at_vertex m ha hp
  constructor
  · intro e
    obtain ⟨p,h,hr⟩ := ha
    obtain ⟨j,hj⟩ := hc.2 p
    have comp : m.cost p (f j) ≤ m.cost p a := by
      apply (m.compare p (m.loc (m.rk a)) _ _).mp
      rw [m.through, ← hw, ← e]
      exact hj
    exact ⟨j,exposed_unique m h hr (fun b => le_trans comp (h b))⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨p,hp'⟩ := hc.1
    have h := hp' j
    rw [m.through, ← hw] at h
    exact le_antisymm h (restriction m f hp hc)

/-- Realization of all exposed objects suffices, even at nonintegral abscissae. -/
theorem rigidity (left : ∀ p : R, ∃ t, ¬p ≤ t) (start : L)
    {P C : X → W} (hp : ∀ x, Boundary m id x (P x))
    (hc : ∀ x, Boundary m f x (C x)) :
    (∀ x, C x = P x) ↔ (∀ a, Exposed m a → ∃ j, f j = a) := by
  constructor
  · exact fun h a ha => (vertex_contact m f ha (hp _) (hc _)).mp (h _)
  · intro all x
    obtain ⟨p,h⟩ := (hc x).1
    obtain ⟨a,ha,he⟩ := support_has_vertex m left start p
    obtain ⟨j,rfl⟩ := all a he
    obtain ⟨b,hb⟩ := (hp x).2 p
    exact le_antisymm (le_trans (h j) (le_trans ((m.compare p x _ _).mpr (ha b)) hb))
      (restriction m f (hp x) (hc x))

/-- The order reversing ordinate change is w ↦ D − w in the application.
The x argument already denotes the omitted rank. -/
structure Reflection (W : Type) [LE W] where
  turn : W → W
  reverse : ∀ u v, turn u ≤ turn v ↔ v ≤ u
  twice : ∀ u, turn (turn u) = u

variable (d : Reflection W)

def Upper (x : X) (v : W) : Prop :=
  (∃ p, ∀ j, d.turn (m.height p x (f j)) ≤ v) ∧
  (∀ p, ∃ j, v ≤ d.turn (m.height p x (f j)))

omit [IsLinearOrder R] [IsLinearOrder W] in
theorem reflect_boundary (h : Upper m f d x v) : Boundary m f x (d.turn v) := by
  obtain ⟨⟨p,hp⟩,lo⟩ := h
  constructor
  · refine ⟨p,fun j => ?_⟩
    rw [← d.reverse, d.twice]
    exact hp j
  · intro q
    obtain ⟨j,hj⟩ := lo q
    refine ⟨j,?_⟩
    rw [← d.reverse, d.twice]
    exact hj

omit [IsLinearOrder R] in
theorem comparison (hp : Boundary m id x v) (hu : Upper m f d x c) : c ≤ d.turn v := by
  rw [← d.reverse, d.twice]
  exact restriction m f hp (reflect_boundary m f d hu)

omit [IsLinearOrder R] in
theorem reflected_contact {a : L} (ha : Exposed m a)
    (hp : Boundary m id (m.loc (m.rk a)) v) (hu : Upper m f d (m.loc (m.rk a)) c) :
    c = d.turn v ↔ ∃ j, f j = a := by
  rw [← vertex_contact m f ha hp (reflect_boundary m f d hu)]
  constructor
  · intro h
    rw [h,d.twice]
  · intro h
    rw [← h,d.twice]

theorem reflected_rigidity (left : ∀ p : R, ∃ t, ¬p ≤ t) (start : L)
    {P F : X → W} (hp : ∀ x, Boundary m id x (P x))
    (hf : ∀ x, Upper m f d x (F x)) :
    (∀ x, F x = d.turn (P x)) ↔ (∀ a, Exposed m a → ∃ j, f j = a) := by
  have h : ∀ x, Boundary m f x (d.turn (F x)) := fun x => reflect_boundary m f d (hf x)
  rw [← rigidity m f left start hp h]
  constructor
  · intro k x
    rw [k x,d.twice]
  · intro k x
    rw [← k x,d.twice]

omit [IsLinearOrder R] in
/-- Fixed rank. Every equally good view must be the same view. -/
theorem raw_unique (inj : Function.Injective f) {j : V} (ha : Exposed m (f j))
    {i : V} (hr : m.rk (f i) = m.rk (f j))
    (hi : d.turn (m.weight (f j)) ≤ d.turn (m.weight (f i))) : i = j := by
  obtain ⟨p,h,hrk⟩ := ha
  have hcost : m.cost p (f i) ≤ m.cost p (f j) := by
    apply (m.compare p (m.loc (m.rk (f i))) _ _).mp
    rw [m.through,hr,m.through]
    exact (d.reverse _ _).mp hi
  exact inj (exposed_unique m h hrk (fun b => le_trans hcost (h b)))

omit [IsLinearOrder R] in
theorem vertex_recovery (inj : Function.Injective f) {a : L} (ha : Exposed m a)
    (hp : Boundary m id (m.loc (m.rk a)) v) (hu : Upper m f d (m.loc (m.rk a)) c)
    (eq : c = d.turn v) :
    ∃ j, f j = a ∧ d.turn (m.weight (f j)) = c ∧
      ∀ i, m.rk (f i) = m.rk a → c ≤ d.turn (m.weight (f i)) → i = j := by
  obtain ⟨j,rfl⟩ := (reflected_contact m f d ha hp hu).mp eq
  rw [eq, at_vertex m ha hp]
  exact ⟨j,rfl,rfl,fun _ hr hi => raw_unique m f d inj ha hr hi⟩

end CoordinateEntropy.Polygon
