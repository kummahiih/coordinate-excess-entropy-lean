import Init

/-!
Parametric minimization and the complete tie rule.

A price is supplied as a modular correction to be added to the objective.
For a section S the correction is minus the price times the size of S.
Only the order of sums is used, so no division or multiplication is needed.
-/

namespace CoordinateEntropy.Prices

universe u v

abbrev Region (ι : Type u) := ι → Prop

variable {ι : Type u} {W : Type v}

def Incl (s t : Region ι) : Prop := ∀ i, s i → t i
def meet (s t : Region ι) : Region ι := fun i => s i ∧ t i
def join (s t : Region ι) : Region ι := fun i => s i ∨ t i

/-- A list may repeat coordinates. Only coverage matters. -/
def Covered (ι : Type u) : Prop := ∃ xs : List ι, ∀ i, i ∈ xs

/-- The order and addition laws used in the proofs. -/
structure Laws (W : Type v) [LE W] [Add W] : Prop where
  total : ∀ a b : W, a ≤ b ∨ b ≤ a
  trans : ∀ {a b c : W}, a ≤ b → b ≤ c → a ≤ c
  right : ∀ a b c : W, a + c ≤ b + c ↔ a ≤ b
  left : ∀ a b c : W, c + a ≤ c + b ↔ a ≤ b
  comm : ∀ a b : W, a + b = b + a
  mix : ∀ a b c d : W, (a + b) + (c + d) = (a + c) + (b + d)

def Minimizes [LE W] (f : Region ι → W) (s : Region ι) : Prop :=
  ∀ t, f s ≤ f t

def Modular [Add W] (p : Region ι → W) : Prop :=
  ∀ s t, p (meet s t) + p (join s t) = p s + p t

def Submodular [LE W] [Add W] (f : Region ι → W) : Prop :=
  ∀ s t, f (meet s t) + f (join s t) ≤ f s + f t

def Adjust [Add W] (f p : Region ι → W) : Region ι → W :=
  fun s => f s + p s

/-- q discounts every strict enlargement more than p does. -/
def StrictShift [LE W] [Add W] (p q : Region ι → W) : Prop :=
  ∀ t s, Incl t s → ¬ Incl s t → ¬ (p s + q t ≤ p t + q s)

section
variable [LE W] [Add W]

theorem Laws.add_le (L : Laws W) {a b c d : W} (h : a ≤ b) (k : c ≤ d) :
    a + c ≤ b + d :=
  L.trans ((L.right a b c).mpr h) ((L.left c d b).mpr k)

theorem adjust_submodular (L : Laws W) {f p : Region ι → W}
    (hf : Submodular f) (hp : Modular p) : Submodular (Adjust f p) := by
  intro s t
  unfold Adjust
  rw [L.mix, L.mix (f s) (p s), hp s t]
  exact (L.right _ _ _).mpr (hf s t)

/-- Intersecting with any minimizer cannot raise the cost. -/
theorem meet_le (L : Laws W) {f : Region ι → W} (hf : Submodular f)
    {t : Region ι} (ht : Minimizes f t) (s : Region ι) :
    f (meet s t) ≤ f s := by
  apply (L.right _ _ (f t)).mp
  exact L.trans ((L.left _ _ _).mpr (ht (join s t))) (hf s t)

/-- Both extremal tie operations preserve optimality. -/
theorem closed (L : Laws W) {f : Region ι → W} (hf : Submodular f)
    {s t : Region ι} (hs : Minimizes f s) (ht : Minimizes f t) :
    Minimizes f (meet s t) ∧ Minimizes f (join s t) := by
  refine ⟨fun u => L.trans (meet_le L hf ht s) (hs u), ?_⟩
  have hj : f (join s t) ≤ f t := by
    apply (L.left _ _ (f s)).mp
    exact L.trans ((L.right _ _ _).mpr (hs (meet s t))) (hf s t)
  exact fun u => L.trans hj (ht u)

/-- Every optimizer at the lower price lies in every optimizer at the
higher one. In fact modularity of the lower correction is unnecessary. -/
theorem nested (L : Laws W) {f p q : Region ι → W} (hf : Submodular f)
    (hq : Modular q) (shift : StrictShift p q)
    {s t : Region ι} (hs : Minimizes (Adjust f p) s)
    (ht : Minimizes (Adjust f q) t) : Incl s t := by
  have h := L.add_le (hs (meet s t)) (meet_le L (adjust_submodular L hf hq) ht s)
  unfold Adjust at h
  rw [L.mix, L.mix (f (meet s t)) (p (meet s t))] at h
  rw [L.comm (f (meet s t)) (f s)] at h
  have hc := (L.left _ _ _).mp h
  have incl : Incl s (meet s t) := Classical.byContradiction fun hno =>
    shift (meet s t) s (fun _ hx => hx.1) hno hc
  exact fun i hi => (incl i hi).2

end

private theorem outside_min [LE W] [Add W] (L : Laws W) (f : Region ι → W)
    (xs : List ι) (b : Region ι) :
    ∃ s, ∀ t, (∀ i, i ∉ xs → (t i ↔ b i)) → f s ≤ f t := by
  induction xs generalizing b with
  | nil =>
    refine ⟨b, fun t ht => ?_⟩
    have e : t = b := funext fun i => propext (ht i (by simp))
    rw [e]
    exact (L.total _ _).elim id id
  | cons x xs ih =>
    obtain ⟨s₁, h₁⟩ := ih (fun i => i = x ∨ b i)
    obtain ⟨s₂, h₂⟩ := ih (fun i => i ≠ x ∧ b i)
    have compare : ∀ t, (∀ i, i ∉ x :: xs → (t i ↔ b i)) →
        f s₁ ≤ f t ∨ f s₂ ≤ f t := by
      intro t ht
      by_cases hx : t x
      · left
        apply h₁ t
        intro i hi
        by_cases e : i = x
        · exact ⟨fun _ => Or.inl e, fun _ => e.symm ▸ hx⟩
        · simpa only [e, false_or] using ht i (by simp [e, hi])
      · right
        apply h₂ t
        intro i hi
        by_cases e : i = x
        · subst i
          simp [hx]
        · simpa only [e, ne_eq, not_false_eq_true, true_and] using ht i (by simp [e, hi])
    rcases L.total (f s₁) (f s₂) with h | h
    · exact ⟨s₁, fun t ht => (compare t ht).elim id (L.trans h)⟩
    · exact ⟨s₂, fun t ht => (compare t ht).elim (L.trans h) id⟩

theorem exists_min [LE W] [Add W] (L : Laws W) (cover : Covered ι) (f : Region ι → W) :
    ∃ s, Minimizes f s := by
  obtain ⟨xs, all⟩ := cover
  obtain ⟨s, hs⟩ := outside_min L f xs (fun _ => False)
  exact ⟨s, fun t => hs t (fun i hi => False.elim (hi (all i)))⟩

/-- The non-optional coordinates. -/
def Forced (P : Region ι → Prop) : Region ι := fun i => ∀ s, P s → s i
/-- The coordinates that occur in at least one member. -/
def Allowed (P : Region ι → Prop) : Region ι := fun i => ∃ s, P s ∧ s i
/-- y lies below x when choosing x entails choosing y. -/
def Below (P : Region ι → Prop) (y x : ι) : Prop := ∀ s, P s → s x → s y

def Lower (P : Region ι → Prop) (s : Region ι) : Prop :=
  ∀ y x, Below P y x → s x → s y

theorem below_refl (P : Region ι → Prop) (x : ι) : Below P x x :=
  fun _ _ h => h

theorem below_trans {P : Region ι → Prop} {x y z : ι}
    (h : Below P z y) (k : Below P y x) : Below P z x :=
  fun s hs hx => h s hs (k s hs hx)

private theorem combine (P : Region ι → Prop)
    (op : Region ι → Region ι → Region ι)
    (cl : ∀ s t, P s → P t → P (op s t)) (ne : ∃ s, P s)
    (R : ι → Region ι → Prop) (pres : ∀ i s t, R i s ∨ R i t → R i (op s t))
    (each : ∀ i, ∃ s, P s ∧ R i s) (cover : Covered ι) :
    ∃ s, P s ∧ ∀ i, R i s := by
  have partialResult (xs : List ι) : ∃ s, P s ∧ ∀ i, i ∈ xs → R i s := by
    induction xs with
    | nil =>
      obtain ⟨s, hs⟩ := ne
      exact ⟨s, hs, by simp⟩
    | cons x xs ih =>
      obtain ⟨s, hs, rs⟩ := ih
      obtain ⟨t, ht, rt⟩ := each x
      refine ⟨op s t, cl s t hs ht, ?_⟩
      intro i hi
      apply pres
      rcases List.mem_cons.mp hi with h | h
      · exact Or.inr (h.symm ▸ rt)
      · exact Or.inl (rs i h)
  obtain ⟨xs, all⟩ := cover
  obtain ⟨s, hs, rs⟩ := partialResult xs
  exact ⟨s, hs, fun i => rs i (all i)⟩

theorem forced_mem (cover : Covered ι) {P : Region ι → Prop}
    (ne : ∃ s, P s) (cl : ∀ s t, P s → P t → P (meet s t)) : P (Forced P) := by
  have each : ∀ i, ∃ s, P s ∧ (s i → Forced P i) := by
    intro i
    by_cases h : Forced P i
    · obtain ⟨s, hs⟩ := ne
      exact ⟨s, hs, fun _ => h⟩
    · apply Classical.byContradiction
      intro hn
      apply h
      intro s hs
      exact Classical.byContradiction fun hi => hn ⟨s, hs, fun hx => False.elim (hi hx)⟩
  obtain ⟨s, hs, h⟩ := combine P meet cl ne (fun i s => s i → Forced P i)
      (fun _ _ _ a b => a.elim (fun f => f b.1) (fun f => f b.2)) each cover
  have e : s = Forced P := funext fun i => propext ⟨h i, fun hi => hi s hs⟩
  exact e ▸ hs

theorem allowed_mem (cover : Covered ι) {P : Region ι → Prop}
    (ne : ∃ s, P s) (cl : ∀ s t, P s → P t → P (join s t)) : P (Allowed P) := by
  have each : ∀ i, ∃ s, P s ∧ (Allowed P i → s i) := by
    intro i
    by_cases h : Allowed P i
    · obtain ⟨s, hs, hi⟩ := h
      exact ⟨s, hs, fun _ => hi⟩
    · obtain ⟨s, hs⟩ := ne
      exact ⟨s, hs, fun hi => False.elim (h hi)⟩
  obtain ⟨s, hs, h⟩ := combine P join cl ne (fun i s => Allowed P i → s i)
      (fun _ _ _ a b => a.elim (fun f => Or.inl (f b)) (fun f => Or.inr (f b))) each cover
  have e : s = Allowed P := funext fun i => propext ⟨fun hi => ⟨s, hs, hi⟩, h i⟩
  exact e ▸ hs

/-- All ties can be reconstructed from their forced coordinates, allowed
coordinates, and implications between individual coordinates. -/
theorem ideal_iff (cover : Covered ι) {P : Region ι → Prop} (ne : ∃ s, P s)
    (cm : ∀ s t, P s → P t → P (meet s t))
    (cj : ∀ s t, P s → P t → P (join s t)) (a : Region ι) :
    P a ↔ Incl (Forced P) a ∧ Incl a (Allowed P) ∧ Lower P a := by
  constructor
  · intro ha
    exact ⟨fun _ h => h a ha, fun _ h => ⟨a, ha, h⟩, fun _ _ h => h a ha⟩
  rintro ⟨ha, hb, hl⟩
  let Q : Region ι → Prop := fun s => P s ∧ Incl s a
  have nonempty : ∃ s, Q s := ⟨Forced P, forced_mem cover ne cm, ha⟩
  have cl : ∀ s t, Q s → Q t → Q (join s t) :=
    fun s t hs ht => ⟨cj s t hs.1 ht.1, fun i h => Or.elim h (hs.2 i) (ht.2 i)⟩
  have hmax : Q (Allowed Q) := allowed_mem cover nonempty cl
  have ha' : Incl a (Allowed Q) := by
    intro x hx
    let R : Region ι → Prop := fun s => P s ∧ s x
    have cr : ∀ s t, R s → R t → R (meet s t) :=
      fun s t hs ht => ⟨cm s t hs.1 ht.1, hs.2, ht.2⟩
    have hmin : R (Forced R) := forced_mem cover (hb x hx) cr
    refine ⟨Forced R, ⟨hmin.1, ?_⟩, hmin.2⟩
    intro y hy
    exact hl y x (fun s hp hs => hy s ⟨hp, hs⟩) hx
  have e : Allowed Q = a := funext fun i => propext ⟨hmax.2 i, ha' i⟩
  exact e ▸ hmax.1

theorem tie_rule [LE W] [Add W] (L : Laws W) (cover : Covered ι)
    {f p : Region ι → W} (hf : Submodular f) (hp : Modular p) (a : Region ι) :
    let P := Minimizes (Adjust f p)
    P a ↔ Incl (Forced P) a ∧ Incl a (Allowed P) ∧ Lower P a :=
  ideal_iff cover (exists_min L cover (Adjust f p))
    (fun _ _ hs ht => (closed L (adjust_submodular L hf hp) hs ht).1)
    (fun _ _ hs ht => (closed L (adjust_submodular L hf hp) hs ht).2) a


section Uniform
variable [LE W] [Add W] (L : Laws W)

/-- The price contribution is a on a selected coordinate and z otherwise.
Use z = 0 and a = minus the price. -/
noncomputable def contribution (z a : W) (s : Region ι) (i : ι) : W := by
  classical
  exact if s i then a else z

/-- An enumeration without repetition gives the uniform price correction.
Repetitions amount to positive integer multiplicities. -/
noncomputable def toll (z a : W) : List ι → Region ι → W
  | [], _ => z
  | i :: xs, s => contribution z a s i + toll z a xs s

include L

theorem toll_modular (z a : W) (xs : List ι) : Modular (toll z a xs) := by
  intro s t
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h : contribution z a (meet s t) i + contribution z a (join s t) i =
        contribution z a s i + contribution z a t i := by
      by_cases hs : s i <;> by_cases ht : t i <;>
        simp [contribution, meet, join, hs, ht, L.comm]
    simp only [toll]
    rw [L.mix, L.mix (contribution z a s i) (toll z a xs s), h, ih]

private theorem split_le {a b c d : W} (ha : a ≤ b) (hc : c ≤ d)
    (h : b + d ≤ a + c) : b ≤ a ∧ d ≤ c := by
  exact ⟨(L.right b a c).mp (L.trans ((L.left _ _ _).mpr hc) h),
    (L.left d c a).mp (L.trans ((L.right _ _ _).mpr ha) h)⟩

private theorem toll_compare (z a b : W) (hba : b ≤ a) (hab : ¬ a ≤ b)
    (xs : List ι) {t s : Region ι} (hts : Incl t s) :
    (toll z a xs t + toll z b xs s ≤ toll z a xs s + toll z b xs t) ∧
    (toll z a xs s + toll z b xs t ≤ toll z a xs t + toll z b xs s →
      ∀ i, i ∈ xs → s i → t i) := by
  have hrefl (x : W) : x ≤ x := (L.total x x).elim id id
  induction xs with
  | nil => exact ⟨hrefl _, by simp⟩
  | cons i xs ih =>
    have single :
        (contribution z a t i + contribution z b s i ≤
          contribution z a s i + contribution z b t i) ∧
        (contribution z a s i + contribution z b t i ≤
          contribution z a t i + contribution z b s i → s i → t i) := by
      by_cases ht : t i
      · simp [contribution, ht, hts i ht, hrefl]
      by_cases hs : s i
      · simp only [contribution, ht, hs, ite_true, ite_false, L.comm z b]
        exact ⟨(L.right _ _ _).mpr hba, fun h _ => hab ((L.right _ _ _).mp h)⟩
      · simp [contribution, ht, hs, hrefl]
    simp only [toll]
    rw [L.mix, L.mix (contribution z a s i) (toll z a xs s)]
    refine ⟨L.add_le single.1 ih.1, ?_⟩
    intro h j hj
    have parts := split_le L single.1 ih.1 h
    rcases List.mem_cons.mp hj with e | e
    · subst j
      exact single.2 parts.1
    · exact ih.2 parts.2 j e

theorem toll_shift (z a b : W) (hba : b ≤ a) (hab : ¬ a ≤ b)
    {xs : List ι} (cover : ∀ i, i ∈ xs) :
    StrictShift (toll z a xs) (toll z b xs) :=
  fun _ _ hts hst h =>
    hst (fun i => (toll_compare L z a b hba hab xs hts).2 h i (cover i))

theorem uniform_nested (z a b : W) (hba : b ≤ a) (hab : ¬ a ≤ b)
    {xs : List ι} (cover : ∀ i, i ∈ xs) {f : Region ι → W} (hf : Submodular f)
    {s t : Region ι}
    (hs : Minimizes (Adjust f (toll z a xs)) s)
    (ht : Minimizes (Adjust f (toll z b xs)) t) :
    Incl s t :=
  nested L hf (toll_modular L z b xs) (toll_shift L z a b hba hab cover) hs ht

end Uniform
end CoordinateEntropy.Prices
