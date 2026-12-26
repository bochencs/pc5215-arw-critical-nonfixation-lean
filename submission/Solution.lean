import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal NNReal


namespace PC005215

abbrev Site (d : ℕ) := Fin d → ℤ

/-- `none` is a sleep attempt. A jump specifies an axis and whether its sign is positive. -/
abbrev Instruction (d : ℕ) := Option (Fin d × Bool)

instance (d : ℕ) : MeasurableSpace (Instruction d) := ⊤

instance (d : ℕ) : MeasurableSingletonClass (Instruction d) :=
  ⟨fun _ => trivial⟩

abbrev Stacks (d : ℕ) := (Site d × ℕ) → Instruction d

/-- Rates scaled by the common factor `2 * d`. -/
noncomputable def instructionWeight (d : ℕ) (sleepRate : ℝ≥0) : Instruction d → ℝ≥0∞
  | none => (2 * (d : ℝ≥0∞)) * (sleepRate : ℝ≥0∞)
  | some _ => 1

theorem instructionWeight_total (d : ℕ) (sleepRate : ℝ≥0) :
    ∑' i, instructionWeight d sleepRate i = (2 * (d : ℝ≥0∞)) * ((sleepRate : ℝ≥0∞) + 1) := by
  rw [tsum_fintype, Fintype.sum_option]
  simp [instructionWeight, Fintype.card_prod, add_mul, mul_comm]

noncomputable def instructionPMF {d : ℕ} (hd : 0 < d) (sleepRate : ℝ≥0) : PMF (Instruction d) :=
  PMF.normalize (instructionWeight d sleepRate)
    (by rw [instructionWeight_total]; positivity)
    (by rw [instructionWeight_total]; simp [ENNReal.mul_ne_top])

/-- Instructions are independent across both sites and instruction indices. -/
noncomputable def stackLaw {d : ℕ} (hd : 0 < d) (sleepRate : ℝ≥0) : Measure (Stacks d) :=
  Measure.infinitePi fun _ => (instructionPMF hd sleepRate).toMeasure

instance {d : ℕ} (hd : 0 < d) (sleepRate : ℝ≥0) : IsProbabilityMeasure (stackLaw hd sleepRate) := by
  unfold stackLaw
  infer_instance

inductive Cell
  | active (count : ℕ)
  | sleeping
  deriving DecidableEq

def Cell.receive : Cell → Cell
  | .active n => .active (n + 1)
  | .sleeping => .active 2

structure State (d : ℕ) where
  cells : Site d → Cell
  used : Site d → ℕ

def neighbor {d : ℕ} (x : Site d) (axis : Fin d) (positive : Bool) : Site d :=
  Function.update x axis (x axis + if positive then 1 else -1)

/-- A legal toppling consumes one instruction at an occupied active site of the domain.
A jump out of the domain removes the particle. -/
noncomputable def topple {d : ℕ} (domain : Set (Site d)) (tape : Stacks d)
    (s : State d) (x : Site d) : Option (State d) := by
  classical
  exact
    if x ∈ domain then
      match s.cells x with
      | .active (n + 1) =>
        let cells := match tape (x, s.used x) with
          | none => if n = 0 then Function.update s.cells x .sleeping else s.cells
          | some (axis, positive) =>
            let y := neighbor x axis positive
            let afterJump := Function.update s.cells x (.active n)
            if y ∈ domain then Function.update afterJump y (afterJump y).receive else afterJump
        some ⟨cells, Function.update s.used x (s.used x + 1)⟩
      | _ => none
    else none

/-- Execute a finite list of topplings, failing if any toppling is illegal. -/
noncomputable def run {d : ℕ} (domain : Set (Site d)) (tape : Stacks d) :
    List (Site d) → State d → Option (State d)
  | [], s => some s
  | x :: xs, s => (topple domain tape s x).bind (run domain tape xs)

abbrev InitialConfig (d : ℕ) := Site d → ℕ

def initialState {d : ℕ} (η : InitialConfig d) : State d :=
  ⟨fun x => .active (η x), fun _ => 0⟩

def translate {d : ℕ} (a : Site d) (η : InitialConfig d) : InitialConfig d :=
  fun x => η (x + a)

def particlesAtOrigin {d : ℕ} (η : InitialConfig d) : ℝ :=
  (η 0 : ℝ)

/-- Initial laws are translation invariant, ergodic under all lattice shifts,
and have finite mean particle count. -/
def IsErgodicInitialLaw {d : ℕ} (ν : ProbabilityMeasure (InitialConfig d)) : Prop :=
  let μ := (ν : Measure (InitialConfig d))
  (∀ a : Site d, MeasurePreserving (translate a) μ μ) ∧
  (∀ A : Set (InitialConfig d), MeasurableSet A →
    (∀ a : Site d, (translate a) ⁻¹' A =ᵐ[μ] A) →
    μ A = 0 ∨ μ A = 1) ∧
  Integrable (particlesAtOrigin (d := d)) μ

noncomputable def density {d : ℕ} (ν : ProbabilityMeasure (InitialConfig d)) : ℝ :=
  ∫ η, particlesAtOrigin η ∂(ν : Measure (InitialConfig d))

/-- The infinite-volume odometer is infinite at each site if legal finite
lists can topple that site arbitrarily many times. -/
noncomputable def activityEvent (d : ℕ) : Set (InitialConfig d × Stacks d) :=
  {sample | ∀ (x : Site d) (k : ℕ), ∃ schedule : List (Site d),
    k ≤ schedule.count x ∧ (run Set.univ sample.2 schedule (initialState sample.1)).isSome}

noncomputable def activityProbability {d : ℕ} (hd : 0 < d) (sleepRate : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d)) : ℝ≥0∞ :=
  ((ν : Measure (InitialConfig d)).prod (stackLaw hd sleepRate)) (activityEvent d)

/-- The threshold is specified by the two strict sides of the universal phase transition. -/
def IsCriticalDensity {d : ℕ} (hd : 0 < d) (sleepRate : ℝ≥0) (ρc : ℝ) : Prop :=
  0 < ρc ∧ ρc < 1 ∧
  ∀ ν : ProbabilityMeasure (InitialConfig d), IsErgodicInitialLaw ν →
    (density ν < ρc → activityProbability hd sleepRate ν = 0) ∧
    (ρc < density ν → activityProbability hd sleepRate ν = 1)

end PC005215

-- Fair
section
namespace PC005215

/-- Every directed jump recurs infinitely often at every site. -/
def Fair {d : ℕ} (τ : Stacks d) :=
  ∀ (x : Site d) (e : Fin d × Bool) (k : ℕ), ∃ n ≥ k, τ (x,n) = some e

end PC005215
end

-- StackLaw
section
open Filter MeasureTheory Topology
open scoped NNReal ENNReal
namespace PC005215

variable {d : ℕ}

theorem instructionPMF_jump (hd : 0 < d) (rate : ℝ≥0) (e : Fin d × Bool) :
    0 < (instructionPMF hd rate).toMeasure {some e} := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  unfold instructionPMF
  rw [PMF.normalize_apply, instructionWeight_total]
  simp only [instructionWeight, one_mul]
  exact ENNReal.inv_pos.mpr (by finiteness)

/-- Every fixed direction occurs infinitely often. Only the finite cylinder formula is needed. -/
theorem ae_fair (hd : 0 < d) (rate : ℝ≥0) : ∀ᵐ τ ∂stackLaw hd rate, Fair τ := by
  unfold Fair
  simp only [ae_all_iff]
  intro x e k
  let μ := (instructionPMF hd rate).toMeasure
  let bad : Set (Instruction d) := {some e}ᶜ
  have hbad : MeasurableSet bad := (measurableSet_singleton _).compl
  have hq : μ bad < 1 := by
    dsimp only [bad]
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (instructionPMF_jump hd rate e).ne'
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) ?_) bot_le
  refine Filter.Eventually.of_forall fun n => ?_
  let pos : ℕ ↪ Site d × ℕ := ⟨fun i => (x, k + i), by
    intro i j h
    exact Nat.add_left_cancel (congrArg Prod.snd h)⟩
  let S := (Finset.range n).map pos
  have cyl : stackLaw hd rate ((S : Set (Site d × ℕ)).pi (fun _ => bad)) = μ bad ^ n := by
    unfold stackLaw
    rw [Measure.infinitePi_pi _ (fun _ _ => hbad), Finset.prod_const]
    simp only [S, Finset.card_map, Finset.card_range, μ]
  change _ ≤ μ bad ^ n
  rw [← cyl]
  apply measure_mono
  intro τ hτ
  rw [Set.mem_pi]
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  exact fun h => hτ ⟨k+i, Nat.le_add_right _ _, h⟩

end PC005215
end

-- Local
section
namespace PC005215

variable {d : ℕ}

namespace Cell

def ready : Cell → Prop
  | .active (_ + 1) => True
  | _ => False

def receiveN (c : Cell) : ℕ → Cell
  | 0 => c
  | m + 1 => (c.receiveN m).receive

@[simp] theorem receiveN_zero (c : Cell) : c.receiveN 0 = c := rfl

@[simp] theorem receiveN_succ (c : Cell) (m : ℕ) :
    c.receiveN (m + 1) = (c.receiveN m).receive := rfl

@[simp] theorem receiveN_active (k m : ℕ) :
    (active k).receiveN m = active (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [ih, receive, Nat.add_assoc]

theorem ready_receiveN {c : Cell} (h : c.ready) (m : ℕ) : (c.receiveN m).ready := by
  cases c with
  | sleeping => cases h
  | active n =>
    cases n with
    | zero => cases h
    | succ n => simp [Nat.succ_add, ready]

/-- Execute the local part of an instruction, leaving delivery to the recipient separate. -/
def step (i : Instruction d) : Cell → Option Cell
  | .active (n + 1) =>
    some (match i with
      | none => if n = 0 then sleeping else active (n + 1)
      | some _ => active n)
  | _ => none

theorem step_ready {i : Instruction d} {c c' : Cell} (h : c.step i = some c') : c.ready := by
  cases c with
  | sleeping => cases h
  | active n => cases n <;> simp_all [step, ready]

theorem step_receive {i : Instruction d} {c c' : Cell} (h : c.step i = some c') :
    c.receive.step i = some c'.receive := by
  cases c with
  | sleeping => cases h
  | active n =>
    cases n with
    | zero => cases h
    | succ n =>
      cases i <;> cases n <;> simp only [step, Option.some.injEq] at h <;> subst c' <;> rfl

theorem step_receiveN {i : Instruction d} {c c' : Cell} (h : c.step i = some c') (m : ℕ) :
    (c.receiveN m).step i = some (c'.receiveN m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact step_receive ih

end Cell

/-- Read a prefix of the stack at one site with no further arrivals. -/
def localRun (τ : Stacks d) (x : Site d) : ℕ → Cell → Option Cell
  | 0, c => some c
  | n + 1, c => (localRun τ x n c).bind (Cell.step (τ (x, n)))

variable {τ : Stacks d} {x : Site d} {n : ℕ} {c c' : Cell}

theorem localRun_receiveN (h : localRun τ x n c = some c') (m : ℕ) :
    localRun τ x n (c.receiveN m) = some (c'.receiveN m) := by
  induction n generalizing c' with
  | zero =>
    simp [localRun] at h
    subst c'
    rfl
  | succ n ih =>
    simp only [localRun, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, hstep⟩ := h
    exact ⟨_, ih hb, Cell.step_receiveN hstep m⟩

theorem localRun_increase {k l : ℕ} (h : localRun τ x n (.active k) = some c)
    (hkl : k ≤ l) : localRun τ x n (.active l) = some (c.receiveN (l - k)) := by
  simpa only [Cell.receiveN_active, Nat.add_sub_of_le hkl] using localRun_receiveN h (l-k)

theorem localRun_ready_mono {k l : ℕ} (h : localRun τ x n (.active k) = some c)
    (hc : c.ready) (hkl : k ≤ l) (h' : localRun τ x n (.active l) = some c') :
    c'.ready := by
  rw [localRun_increase h hkl] at h'
  exact Option.some.inj h' ▸ Cell.ready_receiveN hc (l - k)

theorem neighbor_ne (x : Site d) (i : Fin d) (b : Bool) : neighbor x i b ≠ x := by
  intro h
  have hi := congrFun h i
  cases b <;> simp [neighbor] at hi

@[simp] theorem neighbor_undo (x : Site d) (i : Fin d) (b : Bool) :
    neighbor (neighbor x i b) i (!b) = x := by
  ext j
  by_cases e : j = i
  · subst j
    cases b <;> simp [neighbor]
  · simp [neighbor, e]

variable {D : Set (Site d)} {s t : State d} {xs : List (Site d)}

theorem topple_spec (h : topple D τ s x = some t) :
    x ∈ D ∧ (s.cells x).ready ∧
    t.used = Function.update s.used x (s.used x + 1) ∧
    (s.cells x).step (τ (x, s.used x)) = some (t.cells x) ∧
    ∀ y ∈ D, y ≠ x →
      t.cells y = match τ (x, s.used x) with
        | none => s.cells y
        | some (i, b) =>
          if neighbor x i b = y then (s.cells y).receive else s.cells y := by
  classical
  unfold topple at h
  split at h
  · rename_i hx
    cases hs : s.cells x with
    | sleeping => simp [hs] at h
    | active n =>
      cases n with
      | zero => simp [hs] at h
      | succ n =>
        cases hi : τ (x, s.used x) with
        | none =>
          simp only [hs, hi, Option.some.injEq] at h
          subst t
          refine ⟨hx, trivial, rfl, ?_, ?_⟩
          · by_cases hn : n = 0 <;> simp [Cell.step, hn, hs]
          · intro y hy hne
            by_cases hn : n = 0 <;> simp [hn, hne]
        | some j =>
          obtain ⟨i,b⟩ := j
          simp only [hs, hi, Option.some.injEq] at h
          subst t
          refine ⟨hx, trivial, rfl, ?_, ?_⟩
          · by_cases hz : neighbor x i b ∈ D <;>
              simp [hz, Cell.step, (neighbor_ne x i b).symm]
          · intro y hy hne
            by_cases e : neighbor x i b = y
            · subst y
              simp [hy, hne]
            · by_cases hz : neighbor x i b ∈ D <;> simp [hz, hne, e, Ne.symm e]
  · contradiction

theorem run_used_count (h : run D τ xs s = some t) (y : Site d) :
    t.used y = s.used y + xs.count y := by
  induction xs generalizing s with
  | nil =>
    simp [run] at h
    subst t
    simp
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hut⟩ := h
    rw [ih hut, (topple_spec hu).2.2.1]
    by_cases e : y = x
    · subst y
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [e, Ne.symm e]

theorem run_initial_used {η : InitialConfig d} (h : run D τ xs (initialState η) = some t)
    (y : Site d) : t.used y = xs.count y := by
  simpa [initialState] using run_used_count h y

end PC005215
end

-- Budget
section
namespace PC005215

variable {d : ℕ}

abbrev Direction (d : ℕ) := Fin d × Bool

def source (x : Site d) (e : Direction d) := neighbor x e.1 (!e.2)

@[simp] theorem source_iff (x y : Site d) (e : Direction d) :
    source y e = x ↔ neighbor x e.1 e.2 = y := by
  constructor
  · intro h
    subst x
    simpa only [source, Bool.not_not] using neighbor_undo y e.1 (!e.2)
  · intro h
    subst y
    exact neighbor_undo x e.1 e.2

def jumpCount (τ : Stacks d) (x : Site d) (e : Direction d) (n : ℕ) :=
  ∑ j ∈ Finset.range n, if τ (x, j) = some e then 1 else 0

theorem jumpCount_mono (τ : Stacks d) (x : Site d) (e : Direction d) :
    Monotone (jumpCount τ x e) := by
  intro n m hnm
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hnm)

/-- Count all deliveries to a site from the prescribed stack prefixes of its neighbors. -/
def incoming (τ : Stacks d) (v : Site d → ℕ) (y : Site d) :=
  ∑ e : Direction d, jumpCount τ (source y e) e (v (source y e))

theorem incoming_mono (τ : Stacks d) {u v : Site d → ℕ} (h : u ≤ v) (y : Site d) :
    incoming τ u y ≤ incoming τ v y := by
  apply Finset.sum_le_sum
  intro e _
  exact jumpCount_mono τ _ e (h _)

def delivery (x y : Site d) : Instruction d → ℕ
  | none => 0
  | some (i,b) => if neighbor x i b = y then 1 else 0

@[simp] theorem delivery_self (x : Site d) (i : Instruction d) : delivery x x i = 0 := by
  cases i with
  | none => rfl
  | some e => simp [delivery, neighbor_ne]

theorem incoming_update (τ : Stacks d) (v : Site d → ℕ) (x y : Site d) :
    incoming τ (Function.update v x (v x + 1)) y =
      incoming τ v y + delivery x y (τ (x, v x)) := by
  classical
  let f (e : Direction d) :=
    if τ (x, v x) = some e then (if source y e = x then 1 else 0 : ℕ) else 0
  have hf : ∑ e, f e = delivery x y (τ (x, v x)) := by
    cases hi : τ (x, v x) with
    | none => simp [f, hi, delivery]
    | some e => simp [f, hi, delivery]
  rw [← hf]
  unfold incoming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : source y e = x
  · simp only [he, Function.update_self, jumpCount, Finset.sum_range_succ, f, ↓reduceIte]
  · simp only [Function.update_of_ne he, f, he, ↓reduceIte, ite_self, Nat.add_zero]

variable {τ : Stacks d} {D : Set (Site d)} {η : InitialConfig d}
    {x : Site d} {s t : State d} {xs : List (Site d)}

/-- Local description of a reachable state with every arrival moved to the beginning. -/
def Consistent (D : Set (Site d)) (τ : Stacks d) (η : InitialConfig d) (s : State d) :=
  ∀ x ∈ D, localRun τ x (s.used x) (.active (η x + incoming τ s.used x)) = some (s.cells x)

theorem initial_consistent : Consistent D τ η (initialState η) := by
  intro x _
  simp [initialState, incoming, jumpCount, localRun]

theorem Consistent.topple {u : State d} (hs : Consistent D τ η s)
    (h : PC005215.topple D τ s x = some u) : Consistent D τ η u := by
  obtain ⟨hx, _, hu, hstep, hother⟩ := topple_spec h
  intro y hy
  rw [hu, incoming_update]
  by_cases e : y = x
  · subst y
    simp only [Function.update_self, delivery_self, Nat.add_zero, localRun, hs x hx]
    exact hstep
  rw [Function.update_of_ne e, ← Nat.add_assoc, hother y hy e]
  have hmove (k : ℕ) := localRun_receiveN (hs y hy) k
  simp only [Cell.receiveN_active] at hmove
  cases τ (x, s.used x) with
  | none => simpa [delivery] using hmove 0
  | some p =>
    obtain ⟨i, b⟩ := p
    by_cases a : neighbor x i b = y
    · simpa [delivery, a] using hmove 1
    · simpa [delivery, a] using hmove 0

theorem Consistent.run (hs : Consistent D τ η s) (h : PC005215.run D τ xs s = some t) :
    Consistent D τ η t := by
  induction xs generalizing s with
  | nil =>
    simp [PC005215.run] at h
    exact h ▸ hs
  | cons x xs ih =>
    simp only [PC005215.run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hut⟩ := h
    exact ih (hs.topple hu) hut

theorem run_consistent (h : run D τ xs (initialState η) = some t) : Consistent D τ η t :=
  initial_consistent.run h

/-- Each site has a legal stabilizing local list when supplied with at least
as many arrivals as the prescribed stack prefixes send there. -/
def IsBudget (D : Set (Site d)) (τ : Stacks d) (η : InitialConfig d)
    (v : Site d → ℕ) : Prop :=
  ∀ x ∈ D, ∃ a ≥ incoming τ v x, ∃ c,
    localRun τ x (v x) (.active (η x + a)) = some c ∧ ¬ c.ready

variable {v : Site d → ℕ}

theorem Consistent.isBudget (ht : Consistent D τ η t) (hstable : ∀ x ∈ D, ¬ (t.cells x).ready) :
    IsBudget D τ η t.used := by
  intro x hx
  exact ⟨_, le_rfl, _, ht x hx, hstable x hx⟩

theorem IsBudget.mono {E : Set (Site d)} {ξ : InitialConfig d}
    (h : IsBudget D τ η v) (he : E ⊆ D) (hξ : ξ ≤ η) : IsBudget E τ ξ v := by
  intro x hx
  obtain ⟨a, ha, c, hc, hnot⟩ := h x (he hx)
  have hle := hξ x
  exact ⟨η x - ξ x + a, by omega, c, by rw [← Nat.add_assoc, Nat.add_sub_of_le hle]; exact hc, hnot⟩

theorem IsBudget.topple_le (h : IsBudget D τ η v) (hs : Consistent D τ η s)
    (hle : s.used ≤ v) (ht : topple D τ s x = some t) : t.used ≤ v := by
  obtain ⟨hx, hr, hu, _⟩ := topple_spec ht
  intro y
  rw [hu]
  by_cases e : y = x
  · subst y
    rw [Function.update_self]
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_ne (hle x)
    intro he
    obtain ⟨a, ha, c, hc, hnot⟩ := h x hx
    rw [← he] at hc
    exact hnot (localRun_ready_mono (hs x hx) hr
      (Nat.add_le_add_left ((incoming_mono τ hle x).trans ha) _) hc)
  rw [Function.update_of_ne e]
  exact hle y

theorem IsBudget.run_le (h : IsBudget D τ η v) (hs : Consistent D τ η s)
    (hle : s.used ≤ v) (ht : run D τ xs s = some t) : t.used ≤ v := by
  induction xs generalizing s with
  | nil =>
    simp [run] at ht
    exact ht ▸ hle
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at ht
    obtain ⟨u, hu, hut⟩ := ht
    exact ih (hs.topple hu) (h.topple_le hs hle hu) hut

theorem run_count_le_budget (h : IsBudget D τ η v)
    (ht : run D τ xs (initialState η) = some t) (x : Site d) : xs.count x ≤ v x := by
  rw [← run_initial_used ht]
  exact h.run_le initial_consistent (fun _ => Nat.zero_le _) ht x

theorem not_activity_of_budget (h : IsBudget Set.univ τ η v) (x : Site d) :
    (η, τ) ∉ activityEvent d := by
  intro ha
  obtain ⟨l, hl, hr⟩ := ha x (v x + 1)
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hr
  exact Nat.not_succ_le_self _ (hl.trans (run_count_le_budget h hu x))

end PC005215
end

-- Domains
section
namespace PC005215

variable {d : ℕ} {D E : Set (Site d)} {τ : Stacks d} {η ξ : InitialConfig d}
    {x : Site d} {s t : State d} {xs : List (Site d)}

theorem topple_exists (hx : x ∈ D) (hr : (s.cells x).ready) :
    ∃ t, topple D τ s x = some t := by
  unfold topple
  simp only [hx, ↓reduceIte]
  cases h : s.cells x with
  | sleeping => rw [h] at hr; cases hr
  | active n =>
    cases n with
    | zero => rw [h] at hr; cases hr
    | succ n => exact ⟨_, rfl⟩

theorem mem_domain_of_run (h : run D τ xs s = some t) : ∀ y ∈ xs, y ∈ D := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hut⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (topple_spec hu).1
    · exact ih hut _ hy

/-- Replay an initial legal schedule with the same used prefixes, provided
all its sites belong to the new domain and their initial counts only increase. -/
theorem Consistent.replay {s' : State d} (hs : Consistent D τ η s)
    (hs' : Consistent E τ ξ s') (heq : s.used = s'.used)
    (h : PC005215.run D τ xs s = some t)
    (hE : ∀ y ∈ xs, y ∈ E) (hη : ∀ y ∈ xs, η y ≤ ξ y) :
    ∃ t', PC005215.run E τ xs s' = some t' ∧ t.used = t'.used := by
  induction xs generalizing s s' with
  | nil =>
    simp only [PC005215.run, Option.some.injEq] at h
    subst t
    exact ⟨_, rfl, heq⟩
  | cons x xs ih =>
    simp only [PC005215.run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hut⟩ := h
    have hx := hE x List.mem_cons_self
    obtain ⟨hxD, hr, hused, _⟩ := topple_spec hu
    have hc := hs' x hx
    rw [← heq] at hc
    have hr' := localRun_ready_mono (hs x hxD) hr
      (Nat.add_le_add_right (hη x List.mem_cons_self) _) hc
    obtain ⟨u', hu'⟩ := topple_exists (τ := τ) hx hr'
    have heq' : u.used = u'.used := by
      rw [hused, (topple_spec hu').2.2.1, heq]
    obtain ⟨t', ht', heq''⟩ := ih (hs.topple hu) (hs'.topple hu') heq' hut
      (fun y hy => hE y (List.mem_cons_of_mem _ hy))
      (fun y hy => hη y (List.mem_cons_of_mem _ hy))
    exact ⟨t', by simp [PC005215.run, hu', ht'], heq''⟩

theorem replay_initial (h : run D τ xs (initialState η) = some t)
    (hE : ∀ y ∈ xs, y ∈ E) (hη : ∀ y ∈ xs, η y ≤ ξ y) :
    ∃ t', run E τ xs (initialState ξ) = some t' ∧ t.used = t'.used :=
  Consistent.replay (η := η) (ξ := ξ) initial_consistent initial_consistent rfl h hE hη

theorem run_isSome_congr (hD : ∀ y ∈ xs, y ∈ D) (hE : ∀ y ∈ xs, y ∈ E) :
    (run D τ xs (initialState η)).isSome ↔ (run E τ xs (initialState η)).isSome := by
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨t, ht⟩
    exact (replay_initial ht hE (fun _ _ => le_rfl)).imp (fun _ h => h.1)
  · rintro ⟨t, ht⟩
    exact (replay_initial ht hD (fun _ _ => le_rfl)).imp (fun _ h => h.1)

def Stabilizes (D : Set (Site d)) (τ : Stacks d) (η : InitialConfig d)
    (xs : List (Site d)) : Prop :=
  ∃ s, run D τ xs (initialState η) = some s ∧ ∀ x ∈ D, ¬ (s.cells x).ready

theorem Stabilizes.budget (h : Stabilizes D τ η xs) :
    IsBudget D τ η (fun x => xs.count x) := by
  obtain ⟨s, hs, hstable⟩ := h
  have hused : s.used = fun x => xs.count x := funext (run_initial_used hs)
  rw [← hused]
  exact (run_consistent hs).isBudget hstable

theorem Stabilizes.count_le {ys : List (Site d)} (h : Stabilizes E τ ξ ys)
    (hDE : D ⊆ E) (hη : η ≤ ξ) (hr : run D τ xs (initialState η) = some t)
    (x : Site d) : xs.count x ≤ ys.count x :=
  run_count_le_budget (h.budget.mono hDE hη) hr x

theorem Stabilizes.count_eq {ys : List (Site d)} (h : Stabilizes D τ η xs)
    (h' : Stabilizes D τ η ys) (x : Site d) : xs.count x = ys.count x := by
  have hb := h.budget
  have hb' := h'.budget
  obtain ⟨_, hr, _⟩ := h
  obtain ⟨_, hr', _⟩ := h'
  exact le_antisymm (run_count_le_budget hb' hr x) (run_count_le_budget hb hr' x)

theorem activity_iff_finite_legal :
    (η, τ) ∈ activityEvent d ↔
      ∀ (x : Site d) (k : ℕ), ∃ (D : Finset (Site d)) (l : List (Site d)),
        k ≤ l.count x ∧ (run D τ l (initialState η)).isSome := by
  constructor
  · intro h x k
    obtain ⟨l, hl, hr⟩ := h x k
    refine ⟨l.toFinset, l, hl, ?_⟩
    exact (run_isSome_congr (fun _ _ => Set.mem_univ _)
      (fun _ hmem => List.mem_toFinset.mpr hmem)).mp hr
  · intro h x k
    obtain ⟨D, l, hl, hr⟩ := h x k
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hr
    exact ⟨l, hl, (run_isSome_congr (mem_domain_of_run ht)
      (fun _ _ => Set.mem_univ _)).mp hr⟩

/-- Every cofinal family of finite stabilizations tests the original activity event. -/
theorem activity_iff_unbounded {ι : Type*} (V : ι → Set (Site d))
    (hcof : ∀ D : Finset (Site d), ∃ i, (D : Set (Site d)) ⊆ V i)
    (L : ι → List (Site d)) (hL : ∀ i, Stabilizes (V i) τ η (L i)) :
    (η, τ) ∈ activityEvent d ↔
      ∀ (x : Site d) (k : ℕ), ∃ i, k ≤ (L i).count x := by
  constructor
  · intro h x k
    obtain ⟨D, l, hl, hr⟩ := activity_iff_finite_legal.mp h x k
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨i, hi⟩ := hcof D
    exact ⟨i, hl.trans ((hL i).count_le hi le_rfl hs x)⟩
  · intro h x k
    obtain ⟨i, hi⟩ := h x k
    obtain ⟨s, hs, _⟩ := hL i
    obtain ⟨t, ht, _⟩ := replay_initial hs (fun _ _ => Set.mem_univ _) (fun _ _ => le_rfl)
    exact ⟨L i, hi, Option.isSome_iff_exists.mpr ⟨t, ht⟩⟩

end PC005215
end

-- Balance
section
namespace PC005215

variable {d : ℕ} {D : Set (Site d)} {τ : Stacks d} {η : InitialConfig d}
    {x : Site d} {s t : State d} {xs : List (Site d)}

def Cell.mass : Cell → ℕ
  | .active n => n
  | .sleeping => 1

theorem step_mass {c c' : Cell} {i : Instruction d} (h : c.step i = some c') :
    c'.mass + (∑ e : Direction d, if i = some e then 1 else 0) = c.mass := by
  cases c with
  | sleeping => cases h
  | active n =>
    cases n with
    | zero => cases h
    | succ n =>
      cases i <;> cases n <;> simp only [Cell.step, Option.some.injEq] at h <;>
        subst c' <;> simp [Cell.mass]

theorem localRun_mass {c c' : Cell} {n : ℕ} (h : localRun τ x n c = some c') :
    c'.mass + (∑ e, jumpCount τ x e n) = c.mass := by
  induction n generalizing c' with
  | zero =>
    simp only [localRun, Option.some.injEq] at h
    subst c'
    simp [jumpCount]
  | succ n ih =>
    simp only [localRun, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hstep⟩ := h
    have hmass := step_mass hstep
    simp only [jumpCount, Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [add_comm (∑ e, ∑ j ∈ Finset.range n, if τ (x, j) = some e then 1 else 0),
        ← add_assoc, hmass]
    exact ih hb

theorem Consistent.mass (h : Consistent D τ η s) (hx : x ∈ D) :
    (s.cells x).mass + (∑ e, jumpCount τ x e (s.used x)) =
      η x + incoming τ s.used x :=
  localRun_mass (h x hx)

theorem jumpCount_total_le (τ : Stacks d) (x : Site d) (n : ℕ) :
    ∑ e, jumpCount τ x e n ≤ n := by
  unfold jumpCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      cases τ (x, i) <;> simp
    _ = n := by simp

theorem jumpCount_le_incoming (τ : Stacks d) (v : Site d → ℕ) (x : Site d)
    (e : Direction d) :
    jumpCount τ x e (v x) ≤ incoming τ v (neighbor x e.1 e.2) := by
  unfold incoming
  have h := Finset.single_le_sum
    (f := fun i => jumpCount τ (source (neighbor x e.1 e.2) i) i (v (source (neighbor x e.1 e.2) i)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  rwa [(source_iff _ _ e).mpr rfl] at h

theorem used_eq_zero_of_outside (h : run D τ xs (initialState η) = some s)
    (hx : x ∉ D) : s.used x = 0 := by
  rw [run_initial_used h]
  exact List.count_eq_zero_of_not_mem (fun hmem => hx (mem_domain_of_run h x hmem))

variable {V : Finset (Site d)}

/-- Net flux through the boundary, calculated from stack prefixes. -/
def exits (V : Finset (Site d)) (τ : Stacks d) (v : Site d → ℕ) :=
  ∑ x ∈ V, ∑ e : Direction d,
    if neighbor x e.1 e.2 ∈ V then 0 else jumpCount τ x e (v x)

theorem incoming_sum (τ : Stacks d) (v : Site d → ℕ) (hv : ∀ x ∉ V, v x = 0) :
    ∑ y ∈ V, incoming τ v y =
      ∑ x ∈ V, ∑ e : Direction d,
        if neighbor x e.1 e.2 ∈ V then jumpCount τ x e (v x) else 0 := by
  have h (y : Site d) (e : Direction d) :
      jumpCount τ (source y e) e (v (source y e)) =
        ∑ x ∈ V, if neighbor x e.1 e.2 = y then jumpCount τ x e (v x) else 0 := by
    simp only [← source_iff, Finset.sum_ite_eq]
    split
    · rfl
    · rename_i hs
      simp [hv _ hs, jumpCount]
  unfold incoming
  simp_rw [h]
  rw [Finset.sum_comm]
  have h' (e : Direction d) :
      ∑ y ∈ V, ∑ x ∈ V, (if neighbor x e.1 e.2 = y then jumpCount τ x e (v x) else 0) =
        ∑ x ∈ V, (if neighbor x e.1 e.2 ∈ V then jumpCount τ x e (v x) else 0) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq]
  simp_rw [h']
  rw [Finset.sum_comm]

theorem run_mass_balance (h : run V τ xs (initialState η) = some s) :
    (∑ y ∈ V, (s.cells y).mass) + exits V τ s.used = ∑ y ∈ V, η y := by
  have ha := Finset.sum_congr (s₁ := V) (s₂ := V) rfl
    (fun x hx => (run_consistent h).mass (x := x) hx)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at ha
  have hb : (∑ x ∈ V, ∑ e, jumpCount τ x e (s.used x)) =
      exits V τ s.used + ∑ y ∈ V, incoming τ s.used y := by
    rw [incoming_sum τ s.used (fun _ hx => used_eq_zero_of_outside h hx)]
    unfold exits
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split <;> simp
  rw [hb, ← add_assoc] at ha
  exact Nat.add_right_cancel ha

theorem run_exit_le (h : run V τ xs (initialState η) = some s)
    (hx : x ∈ V) {e : Direction d} (he : neighbor x e.1 e.2 ∉ V) :
    jumpCount τ x e (s.used x) ≤ ∑ y ∈ V, η y := by
  rw [← run_mass_balance h]
  apply le_trans _ (Nat.le_add_left _ _)
  unfold exits
  apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx)
  have hi := Finset.single_le_sum
    (f := fun j : Direction d =>
      if neighbor x j.1 j.2 ∈ V then 0 else jumpCount τ x j (s.used x))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
  simpa [he] using hi

end PC005215
end

-- Propagation
section
namespace PC005215

variable {d : ℕ} {D : Set (Site d)} {τ : Stacks d} {η : InitialConfig d}
    {x : Site d} {s t : State d} {xs : List (Site d)} {V : Finset (Site d)}

theorem Fair.jumpCount_large (h : Fair τ) (x : Site d) (e : Direction d) (k : ℕ) :
    ∃ n, k ≤ jumpCount τ x e n := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn, hτ⟩ := h x e m
    refine ⟨n + 1, ?_⟩
    have ha := hm.trans (jumpCount_mono τ x e hn)
    simpa only [jumpCount, Finset.sum_range_succ, hτ, ↓reduceIte] using Nat.succ_le_succ ha

theorem run_append (D : Set (Site d)) (τ : Stacks d) (l l' : List (Site d)) (s : State d) :
    run D τ (l ++ l') s = (run D τ l s).bind (run D τ l') := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    simp only [List.cons_append, run]
    cases topple D τ s x <;> simp [ih]

def Reachable (D : Set (Site d)) (τ : Stacks d) (η : InitialConfig d) (s : State d) :=
  ∃ l, run D τ l (initialState η) = some s

def UnboundedAt (D : Set (Site d)) (τ : Stacks d) (η : InitialConfig d) (x : Site d) :=
  ∀ k, ∃ s, Reachable D τ η s ∧ k ≤ s.used x

theorem Reachable.topple (h : Reachable D τ η s) (ht : PC005215.topple D τ s x = some t) :
    Reachable D τ η t := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l ++ [x], by simp [run_append, hl, run, ht]⟩

theorem Reachable.consistent (h : Reachable D τ η s) : Consistent D τ η s := by
  obtain ⟨_, hl⟩ := h
  exact run_consistent hl

theorem not_unbounded_iff :
    ¬ UnboundedAt D τ η x ↔ ∃ k, ∀ s, Reachable D τ η s → s.used x ≤ k := by
  unfold UnboundedAt
  push Not
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, fun s hs => (hk s hs).le⟩
  · rintro ⟨k, hk⟩
    exact ⟨k+1, fun s hs => Nat.lt_succ_of_le (hk s hs)⟩

theorem UnboundedAt.mem (h : UnboundedAt D τ η x) : x ∈ D := by
  by_contra hx
  obtain ⟨s, ⟨_, hr⟩, hs⟩ := h 1
  rw [used_eq_zero_of_outside hr hx] at hs
  omega

theorem UnboundedAt.jumpCount_large (h : UnboundedAt D τ η x) (hf : Fair τ)
    (e : Direction d) (k : ℕ) :
    ∃ s, Reachable D τ η s ∧ k ≤ jumpCount τ x e (s.used x) := by
  obtain ⟨m, hm⟩ := hf.jumpCount_large x e k
  obtain ⟨s, hs, ha⟩ := h m
  exact ⟨s, hs, hm.trans (jumpCount_mono τ x e ha)⟩

/-- One legal instruction removes at most one particle at the firing site. -/
theorem topple_mass (ht : topple D τ s x = some t) :
    (s.cells x).mass ≤ (t.cells x).mass + 1 := by
  have h := step_mass (topple_spec ht).2.2.2.1
  rw [← h]
  cases τ (x, s.used x) <;> simp

theorem Cell.mass_le_one {c : Cell} (hr : ¬ c.ready) : c.mass ≤ 1 := by
  cases c with
  | sleeping => exact le_rfl
  | active m =>
    cases m
    · exact Nat.zero_le _
    · exact (hr trivial).elim

theorem Reachable.bounded_mass (hs : Reachable D τ η s) (hx : x ∈ D) {k : ℕ}
    (hk : ∀ t, Reachable D τ η t → t.used x ≤ k) :
    s.used x + (s.cells x).mass ≤ k + 1 := by
  suffices ∀ n, k ≤ s.used x + n → s.used x + (s.cells x).mass ≤ k + 1 from
    this k (Nat.le_add_left _ _)
  intro n
  induction n generalizing s with
  | zero =>
    intro h
    have hs' := hk s hs
    by_cases hr : (s.cells x).ready
    · obtain ⟨t, ht⟩ := topple_exists (τ := τ) hx hr
      have ha := hk t (hs.topple ht)
      rw [(topple_spec ht).2.2.1, Function.update_self] at ha
      omega
    · exact Nat.add_le_add hs' (Cell.mass_le_one hr)
  | succ n ih =>
    intro h
    have hs' := hk s hs
    by_cases hr : (s.cells x).ready
    · obtain ⟨t, ht⟩ := topple_exists (τ := τ) hx hr
      have he : t.used x = s.used x + 1 := by
        rw [(topple_spec ht).2.2.1, Function.update_self]
      have ha := ih (hs.topple ht) (by omega)
      have hb := topple_mass ht
      omega
    · exact Nat.add_le_add hs' (Cell.mass_le_one hr)

theorem UnboundedAt.neighbor (h : UnboundedAt D τ η x) (hf : Fair τ)
    (e : Direction d) (hy : PC005215.neighbor x e.1 e.2 ∈ D) :
    UnboundedAt D τ η (PC005215.neighbor x e.1 e.2) := by
  by_contra hn
  obtain ⟨k, hk⟩ := not_unbounded_iff.mp hn
  obtain ⟨s, hs, hb⟩ := h.jumpCount_large hf e (k + 2)
  have ha := hb.trans (jumpCount_le_incoming τ s.used x e)
  have hc := hs.bounded_mass hy hk
  have hd := hs.consistent.mass hy
  have he := jumpCount_total_le τ (PC005215.neighbor x e.1 e.2) (s.used (PC005215.neighbor x e.1 e.2))
  omega

theorem UnboundedAt.neighbor_mem_finset (h : UnboundedAt (V : Set (Site d)) τ η x)
    (hf : Fair τ) (e : Direction d) : PC005215.neighbor x e.1 e.2 ∈ V := by
  by_contra he
  obtain ⟨s, ⟨_, hr⟩, hs⟩ := h.jumpCount_large hf e ((∑ y ∈ V, η y) + 1)
  exact Nat.not_succ_le_self _ (hs.trans (run_exit_le hr h.mem he))

theorem Fair.not_unbounded_finset (hf : Fair τ) (hd : 0 < d) (V : Finset (Site d))
    (η : InitialConfig d) (x : Site d) : ¬ UnboundedAt V τ η x := by
  classical
  intro h
  let i : Fin d := ⟨0, hd⟩
  let S := V.filter (UnboundedAt V τ η)
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨h.mem, h⟩⟩
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image (fun z => z i) hS
  have hu := (Finset.mem_filter.mp hy).2
  have hm := hu.neighbor_mem_finset hf (i, true)
  have hn := hu.neighbor hf (i, true) hm
  have hle := hmax _ (Finset.mem_filter.mpr ⟨hm, hn⟩)
  simp [neighbor] at hle

theorem activity_iff_all_unbounded :
    (η, τ) ∈ activityEvent d ↔ ∀ y, UnboundedAt Set.univ τ η y := by
  constructor
  · intro h y k
    obtain ⟨l, hl, hr⟩ := h y k
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hr
    exact ⟨s, ⟨l, hs⟩, by rwa [run_initial_used hs]⟩
  · intro h y k
    obtain ⟨s, ⟨l, hr⟩, hs⟩ := h y k
    exact ⟨l, by rwa [← run_initial_used hr], Option.isSome_iff_exists.mpr ⟨s, hr⟩⟩

/-- Propagate any property closed under signed unit steps to the whole lattice. -/
theorem lattice_connected {P : Site d → Prop} (hx : P x)
    (hstep : ∀ z, P z → ∀ i b, P (neighbor z i b)) (y : Site d) : P y := by
  have hline (z : Site d) (hz : P z) (i : Fin d) (b : Bool) (n : ℕ) :
      P (Function.update z i (z i + n * (if b then 1 else -1))) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have hl := hstep _ ih i b
      cases b <;> simpa [neighbor, add_mul, add_assoc, add_comm, add_left_comm] using hl
  have hreplace (z : Site d) (hz : P z) (i : Fin d) : P (Function.update z i (y i)) := by
    by_cases e : z i ≤ y i
    · have he : z i + (↑(y i - z i).toNat : ℤ) * (if true then 1 else -1) = y i := by
        simp
        omega
      rw [← he]
      exact hline z hz i true (y i - z i).toNat
    · have he : z i + (↑(z i - y i).toNat : ℤ) * (if false then 1 else -1) = y i := by
        simp
        omega
      rw [← he]
      exact hline z hz i false (z i - y i).toNat
  have hfinite (S : Finset (Fin d)) : ∃ z, P z ∧ ∀ i ∈ S, z i = y i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨x, hx, by simp⟩
    | @insert i S _ ih =>
      obtain ⟨z, hz, hmatch⟩ := ih
      refine ⟨_, hreplace z hz i, ?_⟩
      intro j hj
      by_cases e : j = i
      · simp [e]
      · rw [Function.update_of_ne e]
        exact hmatch j ((Finset.mem_insert.mp hj).resolve_left e)
  obtain ⟨z, hz, hmatch⟩ := hfinite Finset.univ
  have he : z = y := funext (fun i => hmatch i (Finset.mem_univ _))
  exact he ▸ hz

theorem UnboundedAt.activity (h : UnboundedAt Set.univ τ η x) (hf : Fair τ) :
    (η, τ) ∈ activityEvent d :=
  activity_iff_all_unbounded.mpr
    (lattice_connected h (fun _ hu i b => hu.neighbor hf (i,b) (Set.mem_univ _)))

end PC005215
end

-- Stabilization
section
namespace PC005215

variable {d : ℕ} {D : Set (Site d)} {τ : Stacks d} {η : InitialConfig d}
    {x : Site d} {s t : State d} {V : Finset (Site d)}

theorem exists_max_reachable (f : State d → ℕ)
    (hb : ∃ k, ∀ s, Reachable D τ η s → f s ≤ k) :
    ∃ s, Reachable D τ η s ∧ ∀ t, Reachable D τ η t → f t ≤ f s := by
  classical
  let P := fun k => ∀ s, Reachable D τ η s → f s ≤ k
  have he : ∃ k, P k := hb
  have hmax := Nat.find_spec he
  by_cases ha : ∃ s, Reachable D τ η s ∧ f s = Nat.find he
  · obtain ⟨s, hs, h⟩ := ha
    exact ⟨s, hs, by rw [h]; exact hmax⟩
  have hzero : Reachable D τ η (initialState η) := ⟨[], rfl⟩
  have hlt (s : State d) (hs : Reachable D τ η s) : f s < Nat.find he :=
    lt_of_le_of_ne (hmax s hs) (fun h => ha ⟨s, hs, h⟩)
  have hprev : P (Nat.find he - 1) := by
    intro s hs
    have := hlt s hs
    omega
  have := Nat.find_min' he hprev
  have := hlt _ hzero
  omega

theorem exists_max_counts (hb : ∀ y, ¬ UnboundedAt D τ η y) :
    ∃ v : Site d → ℕ, (∀ s, Reachable D τ η s → s.used ≤ v) ∧
      ∀ y, ∃ s, Reachable D τ η s ∧ s.used y = v y := by
  choose s hs hmax using fun y =>
    exists_max_reachable (fun t => t.used y) (not_unbounded_iff.mp (hb y))
  exact ⟨fun y => (s y).used y, fun t ht y => hmax y t ht, fun y => ⟨_, hs y, rfl⟩⟩

theorem Fair.exists_stabilizing (hf : Fair τ) (hd : 0 < d) (V : Finset (Site d))
    (η : InitialConfig d) : ∃ l, Stabilizes V τ η l := by
  obtain ⟨v, hv, _⟩ := exists_max_counts (hf.not_unbounded_finset hd V η)
  obtain ⟨s, hs, hmax⟩ := exists_max_reachable (D := V) (τ := τ) (η := η)
    (fun t => ∑ x ∈ V, t.used x)
    ⟨∑ x ∈ V, v x, fun t ht => Finset.sum_le_sum (fun x _ => hv t ht x)⟩
  obtain ⟨l, hl⟩ := hs
  refine ⟨l, s, hl, ?_⟩
  intro x hx hr
  obtain ⟨t, ht⟩ := topple_exists (τ := τ) hx hr
  have hreach : Reachable V τ η t := Reachable.topple ⟨l, hl⟩ ht
  have hu := (topple_spec ht).2.2.1
  have hlt : ∑ y ∈ V, s.used y < ∑ y ∈ V, t.used y := by
    rw [hu]
    apply Finset.sum_lt_sum
    · intro y _
      by_cases e : y = x <;> simp [e]
    · exact ⟨x, hx, by simp⟩
  exact hlt.not_ge (hmax t hreach)

/-- At finitely many chosen sites a single wired stabilization attains
all the maxima of the infinite-domain counts. -/
theorem realize_max_counts (hf : Fair τ) (hd : 0 < d) {v : Site d → ℕ}
    (hv : ∀ s, Reachable Set.univ τ η s → s.used ≤ v)
    (ha : ∀ y, ∃ s, Reachable Set.univ τ η s ∧ s.used y = v y)
    (S : Finset (Site d)) :
    ∃ (V : Finset (Site d)) (l : List (Site d)),
      S ⊆ V ∧ Stabilizes V τ η l ∧ ∀ y ∈ S, l.count y = v y := by
  classical
  have ha' (y : Site d) : ∃ l, ∃ s, run Set.univ τ l (initialState η) = some s ∧
      l.count y = v y := by
    obtain ⟨s, ⟨l, hl⟩, he⟩ := ha y
    exact ⟨l, s, hl, (run_initial_used hl y).symm.trans he⟩
  choose l s hs he using ha'
  let V := S ∪ S.biUnion (fun y => (l y).toFinset)
  obtain ⟨L, hL⟩ := hf.exists_stabilizing hd V η
  refine ⟨V, L, Finset.subset_union_left, hL, ?_⟩
  intro y hy
  have hb := hL.budget
  obtain ⟨u, hu, _⟩ := hL
  have heV : ∀ z ∈ l y, z ∈ (V : Set (Site d)) := by
    intro z hz
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, List.mem_toFinset.mpr hz⟩)
  obtain ⟨w, hw, _⟩ := replay_initial (hs y) heV (fun _ _ => le_rfl)
  obtain ⟨t, ht, _⟩ := replay_initial hu (fun _ _ => Set.mem_univ _) (fun _ _ => le_rfl)
  apply le_antisymm
  · rw [← run_initial_used ht]
    exact hv t ⟨L, ht⟩ y
  · rw [← he y]
    exact run_count_le_budget hb hw y

theorem Fair.exact_caps (hf : Fair τ) (hd : 0 < d) (h : (η, τ) ∉ activityEvent d) :
    ∃ v : Site d → ℕ, (∀ s, Reachable Set.univ τ η s → s.used ≤ v) ∧
      (∀ y, ∃ s, Reachable Set.univ τ η s ∧ s.used y = v y) ∧
      ∀ y, ∃ c, localRun τ y (v y) (.active (η y + incoming τ v y)) = some c ∧ ¬c.ready := by
  obtain ⟨v, hv, ha⟩ := exists_max_counts (D := Set.univ) (τ := τ) (η := η)
    (fun _ hu => h (hu.activity hf))
  refine ⟨v, hv, ha, ?_⟩
  intro y
  let S := insert y (Finset.univ.image (source y))
  obtain ⟨V, L, hS, ⟨s, hs, hstable⟩, he⟩ := realize_max_counts hf hd hv ha S
  have hy : y ∈ S := Finset.mem_insert_self _ _
  have hyV : y ∈ (V : Set (Site d)) := hS hy
  have hused (z) (hz : z ∈ S) : s.used z = v z := (run_initial_used hs z).trans (he z hz)
  have hin : incoming τ s.used y = incoming τ v y := by
    unfold incoming
    apply Finset.sum_congr rfl
    intro e _
    rw [hused (source y e) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))]
  have hout := run_consistent hs y hyV
  rw [hused y hy, hin] at hout
  exact ⟨_, hout, hstable y hyV⟩

theorem Fair.activity_iff_no_budget (hf : Fair τ) (hd : 0 < d) :
    (η, τ) ∈ activityEvent d ↔ ¬ ∃ v, IsBudget Set.univ τ η v := by
  constructor
  · rintro h ⟨v,hv⟩
    exact not_activity_of_budget hv 0 h
  · intro h
    by_contra ha
    obtain ⟨v, _, _, hv⟩ := hf.exact_caps hd ha
    exact h ⟨v, fun y _ => ⟨_, le_rfl, hv y⟩⟩

end PC005215
end

-- Flux
section
namespace PC005215

variable {d : ℕ}

/-- Terminal vacancies occur in arbitrarily large finite numbers on either side of every coordinate hyperplane. -/
def ManyVacancies (Vac : Site d → Prop) :=
  ∀ (i : Fin d) (b : Bool) (S : Finset (Site d)),
    ∃ y ∉ S, Vac y ∧ (if b then 0 < y i else y i < 0)

abbrev Flow (d : ℕ) := Site d → Direction d → ℕ

namespace Flow

def imports (f : Flow d) (x : Site d) := ∑ e, f (source x e) e

def exports (f : Flow d) (x : Site d) := ∑ e, f x e

def finite (f : Flow d) : Prop := ∃ S : Finset (Site d), ∀ x ∉ S, f x = 0

def bypass (f : Flow d) : Prop := imports f 0 = 0 ∧ exports f 0 = 0

def unitAt (x y : Site d) : ℕ := if x = y then 1 else 0

def edge (x : Site d) (e : Direction d) : Flow d :=
  fun y i => if e = i then unitAt x y else 0

def route (x y : Site d) := ∃ f : Flow d, finite f ∧ bypass f ∧
  ∀ z, imports f z + unitAt x z = exports f z + unitAt y z

@[simp] theorem imports_add (f g : Flow d) (x : Site d) :
    imports (f + g) x = imports f x + imports g x := by
  simp [imports, Finset.sum_add_distrib]

@[simp] theorem exports_add (f g : Flow d) (x : Site d) :
    exports (f + g) x = exports f x + exports g x := by
  simp [exports, Finset.sum_add_distrib]

theorem finite.add {f g : Flow d} (hf : finite f) (hg : finite g) : finite (f+g) := by
  obtain ⟨S, hS⟩ := hf
  obtain ⟨T, hT⟩ := hg
  refine ⟨S ∪ T, ?_⟩
  intro x hx
  simp only [Finset.mem_union, not_or] at hx
  simp [hS x hx.1, hT x hx.2]

theorem bypass.add {f g : Flow d} (hf : bypass f) (hg : bypass g) : bypass (f+g) := by
  simp [bypass, hf.1, hf.2, hg.1, hg.2]

@[simp] theorem imports_edge (x y : Site d) (e : Direction d) :
    imports (edge x e) y = unitAt (neighbor x e.1 e.2) y := by
  simp only [imports, edge, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, unitAt]
  simp only [eq_comm (a := x) (b := source y e), source_iff]

@[simp] theorem exports_edge (x y : Site d) (e : Direction d) :
    exports (edge x e) y = unitAt x y := by
  simp [exports, edge]

variable {x y z : Site d}

theorem route.refl (x : Site d) : route x x :=
  ⟨0, ⟨∅, fun _ _ => rfl⟩, by simp [bypass, imports, exports], by simp [imports, exports]⟩

theorem route.step (hx : x ≠ 0) (i : Fin d) (b : Bool)
    (hy : neighbor x i b ≠ 0) : route x (neighbor x i b) := by
  refine ⟨edge x (i,b), ?_, ?_, ?_⟩
  · refine ⟨{x}, ?_⟩
    intro y h
    have hyx : y ≠ x := by simpa using h
    ext e
    simp [edge, unitAt, Ne.symm hyx]
  · simp [bypass, unitAt, hx, hy]
  · intro z
    simp [add_comm]

theorem route.trans (hxy : route x y) (hyz : route y z) : route x z := by
  obtain ⟨f, hf, hf0, hF⟩ := hxy
  obtain ⟨g, hg, hg0, hG⟩ := hyz
  refine ⟨f+g, hf.add hg, hf0.add hg0, ?_⟩
  intro w
  rw [imports_add, exports_add]
  have := hF w
  have := hG w
  omega

theorem route.line (i : Fin d) (b : Bool) (n : ℕ)
    (hn : ∀ k ≤ n, Function.update x i (x i + (k : ℕ) * (if b then 1 else -1)) ≠ 0) :
    route x (Function.update x i (x i + n * (if b then 1 else -1))) := by
  induction n with
  | zero => simpa using route.refl x
  | succ n ih =>
    have he : neighbor (Function.update x i (x i + n * (if b then 1 else -1))) i b =
        Function.update x i (x i + (n + 1 : ℕ) * (if b then 1 else -1)) := by
      cases b <;> simp [neighbor, add_assoc, add_comm]
    have hr := ih (fun k hk => hn k (Nat.le_succ_of_le hk))
    have ht := route.step (hn n (by omega)) i b (he.symm ▸ hn (n+1) le_rfl)
    rw [he] at ht
    exact hr.trans ht

theorem route.replace (i : Fin d) (a : ℤ)
    (hn : ∀ k : ℤ, (x i ≤ k ∧ k ≤ a) ∨ (a ≤ k ∧ k ≤ x i) →
      Function.update x i k ≠ 0) :
    route x (Function.update x i a) := by
  by_cases h : x i ≤ a
  · have he : x i + (↑(a - x i).toNat : ℤ) * (if true then 1 else -1) = a := by
      simp
      omega
    rw [← he]
    apply route.line
    intro k hk
    apply hn
    left
    simp
    omega
  · have he : x i + (↑(x i - a).toNat : ℤ) * (if false then 1 else -1) = a := by
      simp
      omega
    rw [← he]
    apply route.line
    intro k hk
    apply hn
    right
    simp
    omega

/-- Connect two sites inside the same open coordinate half-space. -/
theorem route.half (i : Fin d)
    (h : (0 < x i ∧ 0 < y i) ∨ (x i < 0 ∧ y i < 0)) : route x y := by
  have hfirst : route x (Function.update x i (y i)) := by
    apply route.replace
    intro k hk he
    have ha := congrFun he i
    simp only [Function.update_self, Pi.zero_apply] at ha
    omega
  have hf (S : Finset (Fin d)) : ∃ z,
      route x z ∧ z i = y i ∧ ∀ j ∈ S, z j = y j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, hfirst, Function.update_self _ _ _, by simp⟩
    | @insert j S _ ih =>
      obtain ⟨z, hz, hzi, hS⟩ := ih
      by_cases e : i = j
      · subst j
        exact ⟨z, hz, hzi, fun k hk => (Finset.mem_insert.mp hk).elim
          (fun he => he.symm ▸ hzi) (hS k)⟩
      have hr : route z (Function.update z j (y j)) := by
        apply route.replace
        intro k _ he
        have ha := congrFun he i
        rw [Function.update_of_ne e, hzi, Pi.zero_apply] at ha
        omega
      refine ⟨_, hz.trans hr, by rw [Function.update_of_ne e, hzi], ?_⟩
      intro k hk
      by_cases ek : k = j
      · simp [ek]
      · rw [Function.update_of_ne ek]
        exact hS k ((Finset.mem_insert.mp hk).resolve_left ek)
  obtain ⟨z, hz, _, hS⟩ := hf Finset.univ
  have he : z = y := funext (fun i => hS i (Finset.mem_univ _))
  exact he ▸ hz

theorem choose_route {Vac : Site d → Prop} (hV : ManyVacancies Vac)
    (S : Finset (Site d)) (e : Direction d) :
    ∃ y ∉ S, Vac y ∧ route (source 0 e) y := by
  obtain ⟨i,b⟩ := e
  obtain ⟨y, hy, hv, hs⟩ := hV i (!b) S
  refine ⟨y, hy, hv, route.half i ?_⟩
  cases b <;> simp_all [source, neighbor]

end Flow

end PC005215
end

-- Bypass
section
namespace PC005215

variable {d : ℕ}

theorem jump_list (F : Direction d → ℕ) :
    ∃ l : List (Direction d), (∀ e, l.count e = F e) ∧ l.length = ∑ e, F e := by
  have h (S : Finset (Direction d)) :
      ∃ l : List (Direction d), (∀ e, l.count e = if e ∈ S then F e else 0) ∧
        l.length = ∑ e ∈ S, F e := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert i S hi ih =>
      obtain ⟨l, hl, hlen⟩ := ih
      refine ⟨List.replicate (F i) i ++ l, ?_, ?_⟩
      · intro e
        by_cases he : e = i
        · subst e
          simp [hl, hi]
        · simp [List.count_replicate, hl, he, Ne.symm he]
      · simp [Finset.sum_insert hi, hlen]
  simpa using h Finset.univ

namespace Flow

variable {Vac : Site d → Prop}

/-- Reroute all requested jumps, using at most one unit of capacity at each vacancy. -/
theorem route_list (hV : ManyVacancies Vac) (l : List (Direction d)) :
    ∃ (f : Flow d) (S : Finset (Site d)), finite f ∧ bypass f ∧
      (∀ y ∈ S, Vac y) ∧
      ∀ x, imports f x + (∑ e : Direction d, if source 0 e = x then l.count e else 0) =
        exports f x + if x ∈ S then 1 else 0 := by
  induction l with
  | nil =>
    exact ⟨0, ∅, ⟨∅, fun _ _ => rfl⟩, by simp [bypass, imports, exports], by simp,
      by simp [imports, exports]⟩
  | cons i l ih =>
    obtain ⟨f, S, hf, hf0, hS, he⟩ := ih
    obtain ⟨y, hy, hv, g, hg, hg0, hG⟩ := choose_route hV S i
    refine ⟨f+g, insert y S, hf.add hg, hf0.add hg0, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hv
      · exact hS _ hz
    intro x
    have h1 : (∑ e : Direction d, if source 0 e = x then (i :: l).count e else 0) =
        (∑ e : Direction d, if source 0 e = x then l.count e else 0) + unitAt (source 0 i) x := by
      have hsum : unitAt (source 0 i) x =
          ∑ e : Direction d, if i = e then unitAt (source 0 e) x else 0 := by simp
      rw [hsum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hei : i = e
      · subst e
        by_cases h : source 0 i = x <;> simp [unitAt, h]
      · simp [hei]
    have h2 : (if x ∈ insert y S then 1 else 0 : ℕ) =
        (if x ∈ S then 1 else 0) + unitAt y x := by
      by_cases h : x = y
      · subst x
        simp [unitAt, hy]
      · simp [unitAt, h, Ne.symm h]
    rw [imports_add, exports_add, h1, h2]
    have := he x
    have := hG x
    omega

def eraseZero (f : Flow d) : Flow d :=
  fun x e => if x = 0 ∨ source 0 e = x then 0 else f x e

theorem eraseZero_bypass (f : Flow d) : bypass (eraseZero f) := by
  simp [bypass, imports, exports, eraseZero]

theorem eraseZero_imports (f : Flow d) (x : Site d) : imports (eraseZero f) x ≤ imports f x := by
  apply Finset.sum_le_sum
  intro e _
  unfold eraseZero
  split <;> simp

theorem eraseZero_exports (f : Flow d) {x : Site d} (hx : x ≠ 0) :
    exports (eraseZero f) x + (∑ e, if source 0 e = x then f (source 0 e) e else 0) =
      exports f x := by
  unfold exports
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : source 0 e = x <;> simp only [eraseZero, hx, he, false_or, ↓reduceIte,
    Nat.zero_add, Nat.add_zero]

/-- Replace finitely many outgoing counts, preserving the local capacity constraints.
The modified counts have no incoming or outgoing jumps at the origin. -/
theorem avoid_zero (f : Flow d) (η : InitialConfig d) (hV : ManyVacancies Vac)
    (hcap : ∀ x, η x + imports f x ≤ exports f x + 1)
    (hslack : ∀ x, Vac x → η x + imports f x ≤ exports f x) :
    ∃ g : Flow d, bypass g ∧
      (∃ S : Finset (Site d), ∀ x ∉ S, g x = f x) ∧
      ∀ x, x ≠ 0 → η x + imports g x ≤ exports g x + 1 := by
  obtain ⟨l, hl, _⟩ := jump_list (fun e => f (source 0 e) e)
  obtain ⟨w, S, hw, hw0, hS, he⟩ := route_list hV l
  refine ⟨eraseZero f + w, (eraseZero_bypass f).add hw0, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hw
    refine ⟨insert 0 (T ∪ Finset.univ.image (source 0)), ?_⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, not_or, not_exists] at hx
    ext e
    simp only [Pi.add_apply, hT x hx.2.1, Pi.zero_apply, add_zero, eraseZero, hx.1,
      hx.2.2 e, false_or, ↓reduceIte]
  intro x hx
  have hwx := he x
  simp only [hl] at hwx
  rw [imports_add, exports_add]
  have h1 := eraseZero_imports f x
  have h2 := eraseZero_exports f hx
  by_cases h : x ∈ S
  · simp only [h, ↓reduceIte] at hwx
    have h3 := hslack x (hS x h)
    omega
  · simp only [h, ↓reduceIte] at hwx
    have h3 := hcap x
    omega

end Flow

end PC005215
end

-- Rewrite
section
namespace PC005215

variable {d : ℕ} {η : InitialConfig d} {τ σ : Stacks d} {x : Site d}

def Prescribes (τ : Stacks d) (x : Site d) (l : List (Direction d)) :=
  (∀ j (hj : j < l.length), τ (x,j) = some l[j]) ∧ τ (x,l.length) = none

theorem jumps_of_prefix {l : List (Direction d)}
    (h : ∀ j (hj : j < l.length), τ (x,j) = some l[j]) (e : Direction d) :
    jumpCount τ x e l.length = l.count e := by
  induction l using List.reverseRecOn with
  | nil => simp [jumpCount]
  | append_singleton l a ih =>
    have hh : ∀ j (hj : j < l.length), τ (x,j) = some l[j] := by
      intro j hj
      rw [h j (by simp; omega), List.getElem_append_left hj]
    have hlast : τ (x, l.length) = some a := by
      rw [h l.length (by simp), List.getElem_append_right le_rfl]
      simp
    have he := ih hh
    unfold jumpCount at he ⊢
    simp only [List.length_append, List.length_singleton, Finset.sum_range_succ, hlast,
      he, List.count_append]
    by_cases h' : a = e <;> simp [h']

theorem Prescribes.counts {l : List (Direction d)} (h : Prescribes τ x l) (e : Direction d) :
    jumpCount τ x e (l.length + 1) = l.count e := by
  have he := jumps_of_prefix h.1 e
  unfold jumpCount at he ⊢
  simp only [Finset.sum_range_succ, h.2, reduceCtorEq, ↓reduceIte, Nat.add_zero, he]

theorem localRun_jumps (n : ℕ)
    (h : ∀ j < n, ∃ e, τ (x,j) = some e) :
    localRun τ x n (.active (n+1)) = some (.active 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have he : localRun τ x n (.active (n+1+1)) = some (.active 2) :=
      localRun_receiveN hprev 1
    obtain ⟨e, he'⟩ := h n (Nat.lt_succ_self _)
    rw [localRun, he, he']
    rfl

theorem Prescribes.stabilizes {l : List (Direction d)} (h : Prescribes τ x l) :
    localRun τ x (l.length + 1) (.active (l.length + 1)) = some .sleeping := by
  have hrun := localRun_jumps (x := x) (τ := τ) l.length
    (fun j hj => ⟨_, h.1 j hj⟩)
  rw [localRun, hrun, h.2]
  rfl

/-- A finite prescription only needs the stack cells up to and including the final sleep. -/
theorem finite_prescription (τ : Stacks d) (V : Finset (Site d))
    (L : Site d → List (Direction d)) :
    ∃ (F : Finset (Site d × ℕ)) (w : F → Instruction d), ∀ σ : Stacks d,
      (∀ i : F, σ i = w i) → (∀ j ∉ F, σ j = τ j) →
      (∀ x ∈ V, Prescribes σ x (L x)) ∧ (∀ x ∉ V, ∀ j, σ (x,j) = τ (x,j)) := by
  let F := V.biUnion fun x => (Finset.range ((L x).length+1)).image (fun j => (x,j))
  have hmem (x : Site d) (j : ℕ) :
      (x,j) ∈ F ↔ x ∈ V ∧ j ≤ (L x).length := by
    simp [F]
  refine ⟨F, fun i => (L i.val.1)[i.val.2]?, ?_⟩
  intro σ hσ hτ
  constructor
  · intro x hx
    constructor
    · intro j hj
      have he := hσ ⟨(x,j), (hmem x j).mpr ⟨hx, hj.le⟩⟩
      exact he.trans (List.getElem?_eq_getElem hj)
    · have he := hσ ⟨(x,(L x).length), (hmem _ _).mpr ⟨hx, le_rfl⟩⟩
      exact he.trans (List.getElem?_eq_none le_rfl)
  · intro x hx j
    exact hτ _ (fun h => hx ((hmem x j).mp h).1)

def prefixFlow (τ : Stacks d) (v : Site d → ℕ) : Flow d :=
  fun y e => jumpCount τ y e (v y)

def ExactTerminal (τ : Stacks d) (η : InitialConfig d) (v : Site d → ℕ)
    (c : Site d → Cell) : Prop :=
  ∀ y, localRun τ y (v y) (.active (η y + incoming τ v y)) = some (c y) ∧ ¬(c y).ready

variable {v : Site d → ℕ} {c : Site d → Cell}

theorem ExactTerminal.capacity (h : ExactTerminal τ η v c) (y : Site d) :
    η y + Flow.imports (prefixFlow τ v) y =
      (c y).mass + Flow.exports (prefixFlow τ v) y :=
  (localRun_mass (h y).1).symm

/-- Realize improved jump counts as an upper budget. The unused part of
the budget can supply a last particle before the final sleep instruction. -/
theorem patch_budget (h0 : η 0 = 0) (ht : ExactTerminal τ η v c)
    (g : Flow d) (hg0 : Flow.bypass g)
    (hg : ∀ y, y ≠ 0 → η y + Flow.imports g y ≤ Flow.exports g y + 1)
    (V : Finset (Site d)) (hV : ∀ y ∉ V, g y = prefixFlow τ v y)
    (L : Site d → List (Direction d)) (hL : ∀ y e, (L y).count e = g y e)
    (hlen : ∀ y, (L y).length = Flow.exports g y)
    (hp : ∀ y ∈ V, Prescribes σ y (L y)) (ho : ∀ y ∉ V, ∀ j, σ (y,j) = τ (y,j))
    (hin : ∀ y ∉ V, Flow.imports g y = incoming τ v y) :
    ∃ u, IsBudget Set.univ σ η u ∧ u 0 = 0 := by
  let u : Site d → ℕ := fun y => if y = 0 then 0 else if y ∈ V then (L y).length+1 else v y
  have hflow : prefixFlow σ u = g := by
    funext y e
    by_cases hy : y = 0
    · subst y
      have hle : g 0 e ≤ Flow.exports g 0 :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
      have he := Nat.eq_zero_of_le_zero (hle.trans hg0.2.le)
      simp [prefixFlow, u, jumpCount, he]
    by_cases hyV : y ∈ V
    · simp only [prefixFlow, u, hy, hyV, ↓reduceIte]
      exact ((hp y hyV).counts e).trans (hL y e)
    rw [hV y hyV]
    simp [prefixFlow, u, hy, hyV, jumpCount, ho y hyV]
  have hin' (y : Site d) : incoming σ u y = Flow.imports g y := by
    rw [← hflow]
    rfl
  refine ⟨u, ?_, by simp [u]⟩
  intro y _
  rw [hin' y]
  by_cases hy : y = 0
  · subst y
    refine ⟨0, hg0.1.le, .active 0, ?_, by simp [Cell.ready]⟩
    simp [u, h0, localRun]
  by_cases hyV : y ∈ V
  · have hcap := hg y hy
    rw [← hlen y] at hcap
    refine ⟨(L y).length + 1 - η y, by omega, .sleeping, ?_, by simp [Cell.ready]⟩
    have he : η y + ((L y).length + 1 - η y) = (L y).length + 1 := by omega
    simp only [u, hy, hyV, ↓reduceIte, he]
    exact (hp y hyV).stabilizes
  rw [hin y hyV]
  refine ⟨_, le_rfl, c y, ?_, (ht y).2⟩
  have hun : u y = v y := by simp [u, hy, hyV]
  have hloc (n : ℕ) (b : Cell) : localRun σ y n b = localRun τ y n b := by
    induction n with
    | zero => rfl
    | succ n ih => rw [localRun, localRun, ih, ho y hyV]
  rw [hun, hloc]
  exact (ht y).1

/-- If the initial origin is vacant and enough terminal vacancies exist,
one finite modification of the stacks suffices to avoid the origin. -/
theorem ExactTerminal.rewrite_zero (ht : ExactTerminal τ η v c)
    (h0 : η 0 = 0) (hVac : ManyVacancies (fun y => (c y).mass = 0)) :
    ∃ (F : Finset (Site d × ℕ)) (w : F → Instruction d), ∀ σ : Stacks d,
      (∀ i : F, σ i = w i) → (∀ j ∉ F, σ j = τ j) →
      ∃ u, IsBudget Set.univ σ η u ∧ u 0 = 0 := by
  have hcap (y : Site d) : η y + Flow.imports (prefixFlow τ v) y ≤
      Flow.exports (prefixFlow τ v) y + 1 := by
    rw [ht.capacity]
    have := Cell.mass_le_one (ht y).2
    omega
  have hslack (y : Site d) (hy : (c y).mass = 0) :
      η y + Flow.imports (prefixFlow τ v) y ≤ Flow.exports (prefixFlow τ v) y := by
    rw [ht.capacity, hy, Nat.zero_add]
  obtain ⟨g, hg0, ⟨S, hS⟩, hg⟩ := Flow.avoid_zero _ η hVac hcap hslack
  let V := S ∪ S.biUnion (fun y => Finset.univ.image
    (fun e : Direction d => neighbor y e.1 e.2))
  have hV (y) (hy : y ∉ V) : g y = prefixFlow τ v y :=
    hS y (fun h => hy (Finset.mem_union_left _ h))
  have hin (y) (hy : y ∉ V) : Flow.imports g y = incoming τ v y := by
    unfold Flow.imports incoming
    apply Finset.sum_congr rfl
    intro e _
    have hne : source y e ∉ S := by
      intro he
      apply hy
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨source y e, he, Finset.mem_image.mpr
        ⟨e, Finset.mem_univ _, (source_iff _ _ _).mp rfl⟩⟩
    rw [hS _ hne]
    rfl
  choose L hL hlen using fun y => jump_list (g y)
  obtain ⟨F, w, hF⟩ := finite_prescription τ V L
  refine ⟨F, w, ?_⟩
  intro σ hσ hτ
  obtain ⟨hp, ho⟩ := hF σ hσ hτ
  exact patch_budget h0 ht g hg0 hg V hV L hL hlen hp ho hin

theorem no_visit_of_zero_budget (hb : IsBudget Set.univ τ η v) (hz : v 0 = 0)
    {l : List (Site d)} (hl : (run Set.univ τ l (initialState η)).isSome) :
    l.count 0 = 0 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hl
  exact Nat.eq_zero_of_le_zero ((run_count_le_budget hb hs 0).trans hz.le)

theorem Fair.exists_exact (hf : Fair τ) (hd : 0 < d) (hn : (η, τ) ∉ activityEvent d) :
    ∃ v c, ExactTerminal τ η v c ∧
      (∀ s, Reachable Set.univ τ η s → s.used ≤ v) ∧
      ∀ y, ∃ s, Reachable Set.univ τ η s ∧ s.used y = v y := by
  obtain ⟨u, hu, ha, he⟩ := hf.exact_caps hd hn
  choose b hb hready using he
  exact ⟨u, b, fun y => ⟨hb y, hready y⟩, hu, ha⟩

end PC005215
end

-- Refresh
section
open MeasureTheory Filter
open scoped NNReal ENNReal
namespace PC005215

variable {d : ℕ}

def refresh (F : Finset (Site d × ℕ)) (w : Stacks d × Stacks d) : Stacks d :=
  fun i => if i ∈ F then w.2 i else w.1 i

theorem refresh_preserving (hd : 0 < d) (r : ℝ≥0) (F : Finset (Site d × ℕ)) :
    MeasurePreserving (refresh F) ((stackLaw hd r).prod (stackLaw hd r)) (stackLaw hd r) := by
  have hm : Measurable (refresh F) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ F
    · simp only [refresh, hi, ↓reduceIte]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [refresh, hi, ↓reduceIte]
      exact (measurable_pi_apply _).comp measurable_fst
  refine ⟨hm, ?_⟩
  unfold stackLaw
  apply Measure.eq_infinitePi
  intro S t ht
  rw [Measure.map_apply hm (MeasurableSet.pi S.countable_toSet (fun i _ => ht i))]
  have hc : refresh F ⁻¹' (S : Set (Site d × ℕ)).pi t =
      ((S.filter fun i => i ∉ F) : Set (Site d × ℕ)).pi t ×ˢ
      ((S.filter fun i => i ∈ F) : Set (Site d × ℕ)).pi t := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa only [refresh, hi.2, ↓reduceIte] using h i hi.1,
        fun i hi => by simpa only [refresh, hi.2, ↓reduceIte] using h i hi.1⟩
    · rintro ⟨h₁,h₂⟩ i hi
      by_cases hf : i ∈ F
      · simpa only [refresh, hf, ↓reduceIte] using h₂ i ⟨hi, hf⟩
      · simpa only [refresh, hf, ↓reduceIte] using h₁ i ⟨hi, hf⟩
  rw [hc, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not S (fun i => i ∈ F) _

theorem stack_cylinder_pos (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)
    (F : Finset (Site d × ℕ)) (σ : Stacks d) :
    0 < stackLaw hd r ((F : Set (Site d × ℕ)).pi (fun i => {σ i})) := by
  unfold stackLaw
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  apply pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply ne_of_gt
  cases σ i with
  | some e => exact instructionPMF_jump hd r e
  | none =>
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    unfold instructionPMF
    rw [PMF.normalize_apply, instructionWeight_total]
    apply ENNReal.mul_pos
    · simp only [instructionWeight]
      positivity
    · exact (ENNReal.inv_pos.mpr (by finiteness)).ne'

/-- Full-measure properties hold simultaneously under every finite edit of a typical tape. -/
theorem ae_finite_changes (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)
    {P : Stacks d → Prop} (hp : ∀ᵐ τ ∂stackLaw hd r, P τ) :
    ∀ᵐ τ ∂stackLaw hd r, ∀ (F : Finset (Site d × ℕ)) (σ : Stacks d),
      (∀ j ∉ F, σ j = τ j) → P σ := by
  rw [ae_all_iff]
  intro F
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((refresh_preserving hd r F).quasiMeasurePreserving.ae hp)] with τ hτ
  intro σ hs
  by_contra he
  apply (stack_cylinder_pos hd r hr F σ).ne'
  rw [ae_iff] at hτ
  refine measure_mono_null ?_ hτ
  intro σ' hm
  change ¬ P (refresh F (τ, σ'))
  have h : refresh F (τ, σ') = σ := by
    funext j
    by_cases hj : j ∈ F
    · simp only [refresh, hj, ↓reduceIte]
      exact Set.mem_pi.mp hm j hj
    · simp only [refresh, hj, ↓reduceIte]
      exact (hs j hj).symm
  rwa [h]

end PC005215
end

-- FiniteCore
section
namespace PC005215.Finite

noncomputable section

abbrev Vec (α : Type) := Finset α → ℝ
abbrev Op (α : Type) := Module.End ℝ (Vec α)

variable {α : Type} [DecidableEq α] [Fintype α]

def point (S : Finset α) : Vec α := Pi.single S 1

omit [Fintype α] in
@[simp] theorem point_apply (S T : Finset α) : point S T = if T = S then 1 else 0 := by
  simp [point, Pi.single_apply]

theorem point_expand (v : Vec α) : ∑ S, v S • point S = v := by
  ext S
  simp [Finset.sum_apply, point_apply]

def weighted (P : α → α → ℝ) (exit : α → ℝ) (X : α → Op α) (i : α) : Op α :=
  exit i • (1 : Op α) + ∑ j, P i j • X j

omit [DecidableEq α] in
theorem weighted_apply (P : α → α → ℝ) (exit : α → ℝ) (X : α → Op α) (i : α)
    (p : Vec α) : weighted P exit X i p = exit i • p + ∑ j, P i j • X j p := by
  simp [weighted, LinearMap.sum_apply]

/-- A strict exit bound with a positive weight on the finite graph. -/
structure Chain (α : Type) [Fintype α] where
  P : α → α → ℝ
  exit : α → ℝ
  P_nonneg : ∀ i j, 0 ≤ P i j
  exit_nonneg : ∀ i, 0 ≤ exit i
  normalized : ∀ i, exit i + ∑ j, P i j = 1
  weight : α → ℝ
  weight_one : ∀ i, 1 ≤ weight i
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  rate_lt_one : rate < 1
  transient : ∀ i, ∑ j, P i j * weight j ≤ rate * weight i
  sleep : ℝ
  sleep_pos : 0 < sleep
  sleep_le_one : sleep ≤ 1

def Chain.t (K : Chain α) := (1 - K.sleep) / K.sleep

omit [DecidableEq α] in
theorem Chain.t_nonneg (K : Chain α) : 0 ≤ K.t :=
  div_nonneg (sub_nonneg.mpr K.sleep_le_one) K.sleep_pos.le

omit [DecidableEq α] in
theorem Chain.weight_pos (K : Chain α) (i : α) : 0 < K.weight i :=
  lt_of_lt_of_le zero_lt_one (K.weight_one i)

/-- The taboo set T suppresses all visits there, including the initial particle.
On vacant stable basis states the lone active can sleep immediately. -/
structure Operators {α : Type} [DecidableEq α] [Fintype α] (K : Chain α) where
  X : Finset α → α → Op α
  nonneg : ∀ T i (p : Vec α), 0 ≤ p → 0 ≤ X T i p
  zero : ∀ T i, i ∈ T → X T i = 0
  restrict : ∀ T i j (p : Vec α), 0 ≤ p → X (insert j T) i p ≤ X T i p
  commute : ∀ T i j, Commute (X T i) (X T j)
  square : ∀ T i, X T i * X T i = weighted K.P K.exit (X T) i * X T i
  first : ∀ (T : Finset α) (i : α) (S : Finset α), i ∉ T → i ∉ S → Disjoint S T →
    X T i (point S) = K.sleep • point (insert i S) +
      (1-K.sleep) • weighted K.P K.exit (X T) i (point S)

namespace Operators

variable {K : Chain α} (A : Operators K)

def M (T : Finset α) (i : α) : Op α := weighted K.P K.exit (A.X T) i

def Z (T : Finset α) (i : α) : Op α :=
  K.sleep⁻¹ • A.X T i - K.t • A.M T i

theorem M_apply (T : Finset α) (i : α) (p : Vec α) :
    A.M T i p = K.exit i • p + ∑ j, K.P i j • A.X T j p :=
  weighted_apply _ _ _ _ _

theorem M_nonneg (T : Finset α) (i : α) {p : Vec α} (hp : 0 ≤ p) :
    0 ≤ A.M T i p := by
  rw [A.M_apply]
  exact add_nonneg (smul_nonneg (K.exit_nonneg i) hp)
    (Finset.sum_nonneg (fun j _ => smul_nonneg (K.P_nonneg i j) (A.nonneg T j p hp)))

theorem Z_vacant {T S : Finset α} {i : α} (hi : i ∉ T) (hs : i ∉ S) (hst : Disjoint S T) :
    A.Z T i (point S) = point (insert i S) := by
  simp only [Z, LinearMap.sub_apply, LinearMap.smul_apply, A.first T i S hi hs hst,
    smul_add, smul_smul, M, Chain.t, div_eq_inv_mul, inv_mul_cancel₀ K.sleep_pos.ne',
    one_smul, add_sub_cancel_right]

theorem Z_taboo {T : Finset α} {i : α} (hi : i ∈ T) :
    A.Z T i = -(K.t • A.M T i) := by
  simp [Z, A.zero T i hi]

end Operators

end

end PC005215.Finite
end

-- Wired
section
open scoped NNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} (D : Finset (Site d))

abbrev Direction (d : ℕ) := Fin d × Bool

def step (i : ↥D) (u : Direction d) : Site d := neighbor i.val u.1 u.2

def prob (d : ℕ) : ℝ := (2 * (d : ℝ))⁻¹

def P (i j : ↥D) : ℝ :=
  ∑ u : Direction d, if step D i u = j.val then prob d else 0

def exit (i : ↥D) : ℝ :=
  ∑ u : Direction d, if step D i u ∈ D then 0 else prob d

theorem prob_nonneg (d : ℕ) : 0 ≤ prob d := by
  unfold prob
  positivity

theorem P_nonneg (i j : ↥D) : 0 ≤ P D i j := by
  apply Finset.sum_nonneg
  intro u _
  split
  · exact prob_nonneg d
  · exact le_rfl

theorem exit_nonneg (i : ↥D) : 0 ≤ exit D i := by
  apply Finset.sum_nonneg
  intro u _
  split
  · exact le_rfl
  · exact prob_nonneg d

theorem P_sum (i : ↥D) (f : ↥D → ℝ) :
    ∑ j, P D i j * f j =
      ∑ u : Direction d, if h : step D i u ∈ D then prob d * f ⟨step D i u, h⟩ else 0 := by
  simp only [P, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  split
  next h =>
    rw [Finset.sum_eq_single (⟨step D i u, h⟩ : ↥D)]
    · simp
    · intro j _ hj
      have hne : step D i u ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [hne]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    have hne : step D i u ≠ j.val := fun he => h (he.symm ▸ j.property)
    simp [hne]

theorem normalized (hd : 0 < d) (i : ↥D) : exit D i + ∑ j, P D i j = 1 := by
  have he := P_sum D i (fun _ => 1)
  simp only [mul_one, dite_eq_ite] at he
  rw [he, exit, ← Finset.sum_add_distrib]
  have hs : ∀ u : Direction d, (if step D i u ∈ D then 0 else prob d) +
      (if step D i u ∈ D then prob d else 0) = prob d := by
    intro u
    split <;> simp
  simp only [hs]
  simp [Direction, prob, Fintype.card_prod]
  field_simp

def coord (a : Fin d) (x : Site d) : ℝ := x a

def cap (a : Fin d) : ℝ :=
  1 + ∑ j : ↥D, (2 * coord a j.val ^ 2 + 2)

theorem cap_one (a : Fin d) : 1 ≤ cap D a := by
  unfold cap
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))

theorem cap_bound (a : Fin d) (i : ↥D) :
    2 * coord a i.val ^ 2 + 2 ≤ cap D a := by
  have hs : 2 * coord a i.val ^ 2 + 2 ≤ ∑ j : ↥D, (2 * coord a j.val ^ 2 + 2) :=
    Finset.single_le_sum (f := fun j : ↥D => 2 * coord a j.val ^ 2 + 2)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  unfold cap
  linarith

def potential (a : Fin d) (x : Site d) : ℝ := cap D a - coord a x ^ 2

theorem potential_one (a : Fin d) (i : ↥D) : 1 ≤ potential D a i.val := by
  unfold potential
  nlinarith [cap_bound D a i, sq_nonneg (coord a i.val)]

theorem potential_step_nonneg (a : Fin d) (i : ↥D) (u : Direction d) :
    0 ≤ potential D a (step D i u) := by
  have hb := cap_bound D a i
  rcases u with ⟨b, s⟩
  by_cases hab : a = b
  · subst b
    cases s <;> simp [potential, coord, step, neighbor] at * <;>
      nlinarith [sq_nonneg ((i.val a : ℝ) - 1), sq_nonneg ((i.val a : ℝ) + 1)]
  · simp [potential, coord, step, neighbor, hab] at *
    nlinarith [sq_nonneg (i.val a : ℝ)]

theorem potential_pair (a : Fin d) (i : ↥D) (b : Fin d) :
    (∑ s : Bool, potential D a (step D i (b,s))) =
      2 * potential D a i.val - (if b = a then 2 else 0) := by
  by_cases h : b = a
  · subst b
    simp [potential, coord, step, neighbor]
    ring
  · simp [potential, coord, step, neighbor, h, Ne.symm h]
    ring

theorem potential_mean (hd : 0 < d) (a : Fin d) (i : ↥D) :
    (∑ u : Direction d, prob d * potential D a (step D i u)) =
      potential D a i.val - 1 / (d : ℝ) := by
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [potential_pair, Finset.sum_sub_distrib]
  simp [prob]
  field_simp

def rate (a : Fin d) : ℝ := 1 - 1 / ((d : ℝ) * cap D a)

theorem rate_nonneg (hd : 0 < d) (a : Fin d) : 0 ≤ rate D a := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 1 ≤ (d : ℝ) * cap D a := one_le_mul_of_one_le_of_one_le hd' (cap_one D a)
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hb)

theorem rate_lt_one (hd : 0 < d) (a : Fin d) : rate D a < 1 := by
  have hc : 0 < cap D a := by linarith [cap_one D a]
  exact sub_lt_self _ (by positivity)

theorem transient (hd : 0 < d) (a : Fin d) (i : ↥D) :
    ∑ j, P D i j * potential D a j.val ≤ rate D a * potential D a i.val := by
  rw [P_sum D i (fun j => potential D a j.val)]
  calc
    _ ≤ ∑ u : Direction d, prob d * potential D a (step D i u) := by
      apply Finset.sum_le_sum
      intro u _
      split
      · exact le_rfl
      · exact mul_nonneg (prob_nonneg d) (potential_step_nonneg D a i u)
    _ = potential D a i.val - 1 / (d : ℝ) := potential_mean D hd a i
    _ ≤ _ := by
      have hc : 0 < cap D a := by linarith [cap_one D a]
      have hp : potential D a i.val ≤ cap D a := sub_le_self _ (sq_nonneg _)
      rw [rate, sub_mul, one_mul]
      apply sub_le_sub_left
      field_simp
      exact hp

def chain (hd : 0 < d) (D : Finset (Site d)) (s : ℝ≥0) (hs : 0 < s) : Chain ↥D where
  P := P D
  exit := exit D
  P_nonneg := P_nonneg D
  exit_nonneg := exit_nonneg D
  normalized := normalized D hd
  weight i := potential D ⟨0, hd⟩ i.val
  weight_one := potential_one D ⟨0, hd⟩
  rate := rate D ⟨0, hd⟩
  rate_nonneg := rate_nonneg D hd ⟨0, hd⟩
  rate_lt_one := rate_lt_one D hd ⟨0, hd⟩
  transient := transient D hd ⟨0, hd⟩
  sleep := (s : ℝ) / (1 + (s : ℝ))
  sleep_pos := by positivity
  sleep_le_one := (div_le_one (by positivity)).mpr (by linarith)

end

end PC005215.Finite.Wired
end

-- Harmonic
section
namespace PC005215

variable {d : ℕ} {V : Finset (Site d)} {τ : Stacks d}
  {η ξ : InitialConfig d} {s t : State d} {xs ys : List (Site d)}

/-- A comparison using the same tape. The extra input can increase the
total final mass by at most its own size, even if it releases old sleepers. -/
theorem total_mass_increase_le (hη : η ≤ ξ)
    (hs : run V τ xs (initialState η) = some s)
    (ht : run V τ ys (initialState ξ) = some t)
    (hstable : ∀ x ∈ V, ¬ (t.cells x).ready) :
    (∑ w ∈ V, (t.cells w).mass) + (∑ w ∈ V, η w) ≤
      (∑ w ∈ V, (s.cells w).mass) + (∑ w ∈ V, ξ w) := by
  have ht' : Stabilizes V τ ξ ys := ⟨t, ht, hstable⟩
  have hu : s.used ≤ t.used := by
    intro x
    rw [run_initial_used hs, run_initial_used ht]
    exact ht'.count_le (Set.Subset.refl _) hη hs x
  have hx : exits V τ s.used ≤ exits V τ t.used := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro e _
    split
    · exact le_rfl
    · exact jumpCount_mono τ x e (hu x)
  have h1 := run_mass_balance hs
  have h2 := run_mass_balance ht
  omega

/-- One additional particle gives at most one additional final particle. -/
theorem total_mass_single_le {i : Site d} (hi : i ∈ V)
    (hs : run V τ xs (initialState η) = some s)
    (ht : run V τ ys (initialState (Function.update η i (η i + 1))) = some t)
    (hstable : ∀ x ∈ V, ¬ (t.cells x).ready) :
    (∑ w ∈ V, (t.cells w).mass) ≤ (∑ w ∈ V, (s.cells w).mass) + 1 := by
  have h : Function.update η i (η i + 1) = fun w => η w + if w = i then 1 else 0 := by
    funext w
    by_cases hw : w = i <;> simp [hw]
  have hle : η ≤ Function.update η i (η i + 1) := by
    rw [h]
    exact fun x => Nat.le_add_right _ _
  have ht' := total_mass_increase_le hle hs ht hstable
  rw [h, Finset.sum_add_distrib] at ht'
  simp [hi] at ht'
  omega

namespace Harmonic

noncomputable section

open Finite.Wired

/-- Extension by zero on sites outside the finite domain. -/
def extend (V : Finset (Site d)) (b : ↥V → ℝ) (y : Site d) : ℝ :=
  if h : y ∈ V then b ⟨y, h⟩ else 0

@[simp] theorem extend_coe (b : ↥V → ℝ) (x : ↥V) : extend V b x.val = b x := by
  simp [extend, x.property]

theorem extend_nonneg {b : ↥V → ℝ} (hb : ∀ i, 0 ≤ b i) (x : Site d) :
    0 ≤ extend V b x := by
  unfold extend
  split
  · apply hb
  · exact le_rfl

theorem extend_sum_le {b : ↥V → ℝ} (hb : ∀ i, 0 ≤ b i) (S : Finset (Site d)) :
    (∑ x ∈ S, extend V b x) ≤ ∑ i, b i := by
  calc
    _ = ∑ x ∈ S ∩ V, extend V b x := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro x hx h
      have hn : x ∉ V := fun hv => h (Finset.mem_inter.mpr ⟨hx, hv⟩)
      simp [extend, hn]
    _ ≤ ∑ x ∈ V, extend V b x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun x _ _ => extend_nonneg hb x)
    _ = _ := by rw [← Finset.sum_finset_coe]; simp

theorem translated_sum_le {b : ↥V → ℝ} (hb : ∀ i, 0 ≤ b i) (z : Site d) :
    (∑ w : ↥V, extend V b (w.val + z)) ≤ ∑ i, b i := by
  have h := extend_sum_le hb (V.image fun w => w + z)
  rw [Finset.sum_image (add_left_injective z).injOn] at h
  exact (Finset.sum_finset_coe (fun w => extend V b (w + z)) V).trans_le h

/-- The sum of expected increments at displacement z. -/
def diagonal (a : ↥V → ↥V → ℝ) (z : Site d) : ℝ :=
   ∑ w : ↥V, extend V (fun i => a i w) (w.val + z)

@[simp] theorem diagonal_zero (a : ↥V → ↥V → ℝ) :
    diagonal a 0 = ∑ i, a i i := by
  simp [diagonal]

theorem diagonal_nonneg {a : ↥V → ↥V → ℝ} (ha : ∀ i w, 0 ≤ a i w) (z : Site d) :
    0 ≤ diagonal a z :=
  Finset.sum_nonneg (fun w _ => extend_nonneg (fun i => ha i w) _)

theorem diagonal_sum_le {a : ↥V → ↥V → ℝ} (ha : ∀ i w, 0 ≤ a i w)
    (hmass : ∀ i, ∑ w, a i w ≤ 1) (S : Finset (Site d)) :
    ∑ z ∈ S, diagonal a z ≤ (V.card : ℝ) := by
  unfold diagonal
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ w : ↥V, ∑ i, a i w := by
      apply Finset.sum_le_sum
      intro w _
      have h := extend_sum_le (fun i => ha i w) (S.image fun z => w.val + z)
      rwa [Finset.sum_image (add_right_injective w.val).injOn] at h
    _ ≤ ∑ _ : ↥V, (1 : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun i _ => hmass i)
    _ = _ := by simp

theorem neighbor_add (w z : Site d) (u : Direction d) :
    neighbor (w + z) u.1 u.2 = w + neighbor z u.1 u.2 := by
  ext k
  by_cases h : k = u.1
  · subst k; simp [neighbor, add_assoc]
  · simp [neighbor, h]

theorem extend_harmonic {b r : ↥V → ℝ} (hb : ∀ i, 0 ≤ b i)
    (harm : ∀ i, b i ≤ r i + ∑ j, P V i j * b j) (x : Site d) :
    extend V b x ≤ extend V r x + ∑ u : Direction d,
      prob d * extend V b (neighbor x u.1 u.2) := by
  by_cases h : x ∈ V
  · have h0 := harm ⟨x,h⟩
    rw [P_sum V _ b] at h0
    rw [show extend V b x = b ⟨x,h⟩ by simp [extend,h],
        show extend V r x = r ⟨x,h⟩ by simp [extend,h]]
    apply h0.trans
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : neighbor x u.1 u.2 ∈ V
    · simp [step, hu, extend]
    · simp [step, hu, extend]
  · rw [show extend V b x = 0 by simp [extend, h],
        show extend V r x = 0 by simp [extend, h], zero_add]
    exact Finset.sum_nonneg (fun _ _ => mul_nonneg (prob_nonneg d) (extend_nonneg hb _))

theorem diagonal_harmonic {a : ↥V → ↥V → ℝ} {r : ↥V → ℝ}
    (ha : ∀ i w, 0 ≤ a i w) (hr : ∀ i, 0 ≤ r i)
    (harm : ∀ i w, a i w ≤ r i + ∑ j, P V i j * a j w) (z : Site d) :
    diagonal a z ≤ (∑ i, r i) + ∑ u : Direction d,
      prob d * diagonal a (neighbor z u.1 u.2) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => extend_harmonic (fun i => ha i w) (fun i => harm i w) (w.val+z))
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)] at h
  simp only [neighbor_add, ← Finset.mul_sum] at h
  simp only [diagonal, ← Finset.mul_sum]
  exact h.trans (add_le_add_left (translated_sum_le hr z) _)

theorem diagonal_max {a : ↥V → ↥V → ℝ} (ha : ∀ i w, 0 ≤ a i w) :
    ∃ x, ∀ z, diagonal a z ≤ diagonal a x := by
  let S := insert (0 : Site d) ((V ×ˢ V).image (fun iw => iw.1 - iw.2))
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image S (diagonal a) (Finset.insert_nonempty _ _)
  refine ⟨x, fun z => ?_⟩
  by_cases hz : z ∈ S
  · exact hx z hz
  have hz' : diagonal a z = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    have hw : w.val + z ∉ V := by
      intro hv
      apply hz
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(w.val+z, w.val),
        Finset.mem_product.mpr ⟨hv,w.property⟩, by simp⟩
    simp [extend, hw]
  rw [hz']
  exact diagonal_nonneg ha _

/-- At a near maximizer a single direction loses at most 2d times the
defect plus 2d times the local error. -/
theorem one_step (hd : 0 < d) {f : Site d → ℝ} {M H : ℝ}
    (hmax : ∀ x, f x ≤ M)
    (hh : ∀ x, f x ≤ H + ∑ u : Direction d, prob d * f (neighbor x u.1 u.2))
    (x : Site d) (e : Direction d) :
    M - f (neighbor x e.1 e.2) ≤ 2 * (d : ℝ) * (M - f x + H) := by
  have hsum : (∑ _ : Direction d, prob d * M) = M := by
    simp [prob, Direction, Fintype.card_prod]
    field_simp
  have hle : prob d * (M - f (neighbor x e.1 e.2)) ≤
      ∑ u : Direction d, prob d * (M - f (neighbor x u.1 u.2)) :=
    Finset.single_le_sum (f := fun u : Direction d => prob d * (M - f (neighbor x u.1 u.2)))
      (fun u _ => mul_nonneg (prob_nonneg d) (sub_nonneg.mpr (hmax _))) (Finset.mem_univ e)
  simp only [mul_sub, Finset.sum_sub_distrib, hsum] at hle
  have hfin : prob d * (M - f (neighbor x e.1 e.2)) ≤ M - f x + H := by
    rw [mul_sub]
    linarith only [hle, hh x]
  exact (inv_mul_le_iff₀ (show 0 < 2 * (d:ℝ) by positivity)).mp hfin

def cost (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => 2 * (d : ℝ) * (cost d k + 1)

theorem cost_nonneg (d k : ℕ) : 0 ≤ cost d k := by
  induction k with
  | zero => simp [cost]
  | succ k ih => rw [cost]; positivity

def ray (x : Site d) (i : Fin d) (k : ℕ) : Site d := Function.update x i (x i + k)

theorem ray_injective (x : Site d) (i : Fin d) : Function.Injective (ray x i) := by
  intro m n h
  simpa [ray] using congrFun h i

theorem along_ray (hd : 0 < d) {f : Site d → ℝ} {H : ℝ} {x : Site d}
    (hmax : ∀ z, f z ≤ f x)
    (hh : ∀ z, f z ≤ H + ∑ u : Direction d, prob d * f (neighbor z u.1 u.2))
    (i : Fin d) (k : ℕ) :
    f x - f (ray x i k) ≤ cost d k * H := by
  induction k with
  | zero => simp [ray, cost]
  | succ k ih =>
    have hz : ray x i (k+1) = neighbor (ray x i k) i true := by
      simp [ray, neighbor, add_assoc]
    rw [hz, cost, mul_assoc, add_mul, one_mul]
    exact (one_step hd hmax hh (ray x i k) (i,true)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left ih _) (by positivity))

def penalty (d n : ℕ) : ℝ := ∑ k ∈ Finset.range n, cost d k

theorem penalty_nonneg (d n : ℕ) : 0 ≤ penalty d n :=
  Finset.sum_nonneg (fun k _ => cost_nonneg d k)

/-- For every finite domain. No comparison between distinct domains is used. -/
theorem diagonal_bound (hd : 0 < d) {a : ↥V → ↥V → ℝ} {r : ↥V → ℝ}
    (ha : ∀ i w, 0 ≤ a i w) (hr : ∀ i, 0 ≤ r i)
    (hmass : ∀ i, ∑ w, a i w ≤ 1)
    (hh : ∀ i w, a i w ≤ r i + ∑ j, P V i j * a j w) (n : ℕ) :
    (n : ℝ) * (∑ i, a i i) ≤ V.card + penalty d n * (∑ i, r i) := by
  obtain ⟨x, hx⟩ := diagonal_max ha
  let i : Fin d := ⟨0, hd⟩
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun k _ => along_ray hd hx (diagonal_harmonic ha hr hh) i k)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul] at h
  have hs := diagonal_sum_le ha hmass ((Finset.range n).image (ray x i))
  rw [Finset.sum_image (ray_injective x i).injOn] at hs
  have h0 := mul_le_mul_of_nonneg_left (hx 0) (Nat.cast_nonneg (α := ℝ) n)
  rw [diagonal_zero] at h0
  unfold penalty
  linarith only [h0, hs, h]

/-- Compare a lower input with a higher one on the same graph. Multiply by n
before taking expectations to avoid dividing by a random quantity. -/
theorem finite_bound (hd : 0 < d) {a : ↥V → ↥V → ℝ} {r : ↥V → ℝ}
    {u v b : ↥V → ℝ} {s : ℝ}
    (ha : ∀ i w, 0 ≤ a i w) (hr : ∀ i, 0 ≤ r i)
    (hmass : ∀ i, ∑ w, a i w ≤ 1)
    (hh : ∀ i w, a i w ≤ r i + ∑ j, P V i j * a j w)
    (hcmp : ∀ i, u i + s * b i ≤ v i + a i i) (n : ℕ) :
    (n : ℝ) * ((∑ i, u i) + s * (∑ i, b i)) ≤
      (n : ℝ) * (∑ i, v i) + V.card + penalty d n * (∑ i, r i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcmp i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add (n : ℝ) (∑ i, v i)] at h'
  linarith only [h', diagonal_bound hd ha hr hmass hh n]

theorem average_bound {u v b r s : ℝ} (hv : V.Nonempty) (n : ℕ)
    (h : (n : ℝ) * (u + s * b) ≤ (n : ℝ) * v + V.card + penalty d n * r) :
    (n : ℝ) * (u / V.card + s * (b / V.card)) ≤
      (n : ℝ) * (v / V.card) + 1 + penalty d n * (r / V.card) := by
  have hV : 0 < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hv
  have h' := div_le_div_of_nonneg_right h hV.le
  simpa only [add_div, mul_div_assoc, div_self hV.ne'] using h'

open Filter Topology in
/-- After averaging over the two inputs, only three asymptotic estimates
are needed. The lower input retains its mass and has a fixed chance b of
no visit. The upper input has an excess mean of at most ε, and its mean
no-visit probability vanishes. -/
theorem limit_bound {u v q r : ℕ → ℝ} {b s ρ ε : ℝ} (d : ℕ)
    (hs : 0 ≤ s)
    (hu : Tendsto u atTop (𝓝 ρ))
    (hv : ∀ k, v k ≤ ρ + ε)
    (hq : ∀ k, b ≤ q k)
    (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ k n : ℕ, (n : ℝ) * (u k + s * q k) ≤
       (n : ℝ) * v k + 1 + penalty d n * r k) :
    s * b ≤ ε := by
  have hl (n : ℕ) : (n : ℝ) * (ρ + s * b) ≤ (n : ℝ) * (ρ + ε) + 1 + penalty d n * 0 := by
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (hu.add tendsto_const_nhds))
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hr))
    filter_upwards with k
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (mul_le_mul_of_nonneg_left
       (add_le_add_right (mul_le_mul_of_nonneg_left (hq k) hs) (u k)) hn).trans
      ((h k n).trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left (hv k) hn) _) _))
  by_contra! hbad
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (s * b - ε))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hbad)).mp hn
  linarith only [hl n, hn']

end
end Harmonic
end PC005215
end

-- PairedSpan
section
namespace PC005215.Finite

noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {K : Chain α}

omit [DecidableEq α] in
theorem Chain.max_principle (K : Chain α) (f : α → ℝ)
    (h : ∀ i, f i ≤ 0 ∨ f i ≤ ∑ j, K.P i j * f j) (x : α) :
    f x ≤ 0 := by
  by_contra! hpos
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset α)
    (fun j => f j / K.weight j) ⟨x, Finset.mem_univ _⟩
  let m := f i / K.weight i
  have hm : 0 < m :=
    lt_of_lt_of_le (div_pos hpos (K.weight_pos x)) (hi x (Finset.mem_univ _))
  have he : f i = m * K.weight i := (div_mul_cancel₀ _ (K.weight_pos i).ne').symm
  have hlt : 0 < f i := he.symm ▸ mul_pos hm (K.weight_pos i)
  have hl (j : α) : f j ≤ m * K.weight j :=
    (div_le_iff₀ (K.weight_pos j)).mp (hi j (Finset.mem_univ _))
  have h1 : f i < f i := calc
    f i ≤ ∑ j, K.P i j * f j := (h i).resolve_left hlt.not_ge
    _ ≤ ∑ j, m * (K.P i j * K.weight j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hl j) (K.P_nonneg i j)
    _ = m * ∑ j, K.P i j * K.weight j := (Finset.mul_sum ..).symm
    _ ≤ m * (K.rate * K.weight i) :=
      mul_le_mul_of_nonneg_left (K.transient i) hm.le
    _ < m * K.weight i := mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_left (K.weight_pos i) K.rate_lt_one) hm
    _ = f i := he.symm
  exact (lt_irrefl _ h1)

omit [DecidableEq α] in
theorem Chain.dirichlet_zero (K : Chain α) (f : α → ℝ)
    (h : ∀ i, f i = 0 ∨ f i = ∑ j, K.P i j * f j) (x : α) :
    f x = 0 := by
  have h1 := K.max_principle f (fun i => (h i).imp Eq.le Eq.le) x
  have h2 : -f x ≤ 0 := by
    apply K.max_principle (fun i => -f i)
    intro i
    rcases h i with hi | hi
    · exact Or.inl (by simp [hi])
    · right
      simp only [mul_neg, Finset.sum_neg_distrib, hi]
      exact le_rfl
  linarith

omit [DecidableEq α] in
theorem Chain.dirichlet_mem {E : Type} [AddCommGroup E] [Module ℝ E]
    (K : Chain α) (W : Submodule ℝ E) (f : α → E) (a : E) (ha : a ∈ W)
    (h : ∀ i, f i ∈ W ∨ f i = K.exit i • a + ∑ j, K.P i j • f j)
    (x : α) : f x ∈ W := by
  let b := Module.Free.chooseBasis ℝ (E ⧸ W)
  rw [← Submodule.Quotient.mk_eq_zero]
  apply b.repr.injective
  ext k
  let ℓ : E →ₗ[ℝ] ℝ := (b.coord k).comp W.mkQ
  have hz : ∀ y ∈ W, ℓ y = 0 := by
    intro y hy
    have hu : W.mkQ y = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hy
    simp [ℓ, hu]
  have hg (i : α) : ℓ (f i) = 0 ∨ ℓ (f i) = ∑ j, K.P i j * ℓ (f j) := by
    rcases h i with hmem | he
    · exact Or.inl (hz _ hmem)
    · right
      rw [he]
      simp [map_sum, hz a ha]
  rw [map_zero, Finsupp.zero_apply]
  exact K.dirichlet_zero (fun i => ℓ (f i)) hg x

namespace Operators

variable (A : Operators K) {T U S : Finset α} {i : α}

def applyList (T : Finset α) (l : List α) (p : Vec α) :=
  l.foldr (fun i => A.X T i) p

theorem X_comm (T : Finset α) (i j : α) (p : Vec α) :
    A.X T i (A.X T j p) = A.X T j (A.X T i p) :=
  DFunLike.congr_fun (A.commute T i j).eq p

theorem applyList_perm (T : Finset α) {l l' : List α} (h : l.Perm l') (p : Vec α) :
    A.applyList T l p = A.applyList T l' p := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (A.X T i) ih
  | swap i j l => exact A.X_comm T j i _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

def squarefree (T S : Finset α) : Vec α := A.applyList T S.toList (point ∅)

@[simp] theorem squarefree_empty (T : Finset α) : A.squarefree T ∅ = point ∅ := by
  simp [squarefree, applyList]

theorem squarefree_insert (T : Finset α) (h : i ∉ S) :
    A.squarefree T (insert i S) = A.X T i (A.squarefree T S) :=
  A.applyList_perm T (Finset.toList_insert h) _

theorem squarefree_repeat (T : Finset α) (h : i ∈ S) :
    A.X T i (A.squarefree T S) = A.M T i (A.squarefree T S) := by
  have hr : A.squarefree T S = A.X T i (A.squarefree T (S.erase i)) := by
    simpa [Finset.insert_erase h] using
      A.squarefree_insert T (Finset.notMem_erase i S)
  rw [hr]
  exact DFunLike.congr_fun (A.square T i) _

abbrev Live (T : Finset α) := { S : Finset α // Disjoint S T }

abbrev Pair (α : Type) := Vec α × Vec α

def paired (T U : Finset α) (S : Live T) : Pair α :=
  (A.squarefree T S, A.squarefree U S)

def space (T U : Finset α) : Submodule ℝ (Pair α) :=
  Submodule.span ℝ (Set.range (A.paired T U))

def both (T U : Finset α) (i : α) : Module.End ℝ (Pair α) :=
  (A.X T i).prodMap (A.X U i)

theorem paired_mem (T U : Finset α) (S : Live T) :
    A.paired T U S ∈ A.space T U :=
  Submodule.subset_span ⟨S, rfl⟩

theorem unit_mem (T U : Finset α) : (point ∅, point ∅) ∈ A.space T U := by
  simpa [paired] using A.paired_mem T U ⟨∅, by simp⟩

theorem both_paired (htu : T ⊆ U) (S : Live T) (i : α) :
    A.both T U i (A.paired T U S) ∈ A.space T U := by
  apply K.dirichlet_mem (A.space T U)
    (fun j => A.both T U j (A.paired T U S)) _ (A.paired_mem T U S)
  intro j
  by_cases h : j ∈ S.val
  · right
    change (A.X T j (A.squarefree T S), A.X U j (A.squarefree U S)) = _
    rw [A.squarefree_repeat T h, A.squarefree_repeat U h, A.M_apply, A.M_apply]
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, both, paired]
  left
  by_cases hj : j ∈ T
  · simp [both, A.zero T j hj, A.zero U j (htu hj)]
  have hd : Disjoint (insert j S.val) T := Finset.disjoint_insert_left.mpr ⟨hj,S.property⟩
  simpa only [paired, both, LinearMap.prodMap_apply, A.squarefree_insert T h,
    A.squarefree_insert U h] using A.paired_mem T U ⟨insert j S.val,hd⟩

theorem both_mem (htu : T ⊆ U) {p : Pair α} (hp : p ∈ A.space T U) (i : α) :
    A.both T U i p ∈ A.space T U := by
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨S, rfl⟩ := hq
    exact A.both_paired htu S i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul a p _ hp => rw [map_smul]; exact Submodule.smul_mem _ _ hp

theorem M_pair (htu : T ⊆ U) {p q : Vec α} (hp : (p,q) ∈ A.space T U) (i : α) :
    (A.M T i p, A.M U i q) ∈ A.space T U := by
  have he : (A.M T i p, A.M U i q) =
      K.exit i • (p,q) + ∑ j, K.P i j • A.both T U j (p,q) := by
    rw [A.M_apply, A.M_apply]
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, both]
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hp)
    (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (A.both_mem htu hp j)))

theorem Z_pair (htu : T ⊆ U) {p q : Vec α} (hp : (p,q) ∈ A.space T U) (i : α) :
    (A.Z T i p, A.Z U i q) ∈ A.space T U := by
  exact Submodule.sub_mem _ (Submodule.smul_mem _ K.sleep⁻¹ (A.both_mem htu hp i))
    (Submodule.smul_mem _ K.t (A.M_pair htu hp i))

end Operators

end

end PC005215.Finite
end

-- Deletion
section
namespace PC005215.Finite

noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {K : Chain α}

def vacant (i : α) : Op α where
  toFun p S := if i ∈ S then 0 else p S
  map_add' p q := by ext S; by_cases h : i ∈ S <;> simp [h]
  map_smul' a p := by ext S; by_cases h : i ∈ S <;> simp [h]

def remove (i : α) : Op α where
  toFun p S := if i ∈ S then 0 else p (insert i S)
  map_add' p q := by ext S; by_cases h : i ∈ S <;> simp [h]
  map_smul' a p := by ext S; by_cases h : i ∈ S <;> simp [h]

omit [Fintype α] in
@[simp] theorem vacant_apply (i : α) (p : Vec α) (S : Finset α) :
    vacant i p S = if i ∈ S then 0 else p S := rfl

omit [Fintype α] in
@[simp] theorem remove_apply (i : α) (p : Vec α) (S : Finset α) :
    remove i p S = if i ∈ S then 0 else p (insert i S) := rfl

omit [Fintype α] in
theorem remove_point {i : α} {S : Finset α} (h : i ∉ S) :
    remove i (point S) = 0 := by
  ext T
  have hne : insert i T ≠ S := fun he => h (he ▸ Finset.mem_insert_self _ _)
  simp [hne]

omit [Fintype α] in
theorem vacant_point {i : α} {S : Finset α} (h : i ∉ S) :
    vacant i (point S) = point S := by
  ext T
  by_cases e : T = S
  · subst T; simp [h]
  · simp [e]

omit [Fintype α] in
theorem remove_insert {i : α} {S : Finset α} (h : i ∉ S) :
    remove i (point (insert i S)) = point S := by
  ext T
  by_cases e : T = S
  · subst T; simp [h]
  by_cases hi : i ∈ T
  · simp [hi, e]
  have hne : insert i T ≠ insert i S := by
    intro he
    apply e
    simpa [hi, h] using congrArg (fun A : Finset α => A.erase i) he
  simp [hi, e, hne]

omit [Fintype α] in
theorem vacant_insert (i : α) (S : Finset α) :
    vacant i (point (insert i S)) = 0 := by
  ext T
  by_cases e : T = insert i S
  · subst T; simp
  · simp [e]

namespace Operators

variable (A : Operators K) {T U S : Finset α} {i : α}

def D (T : Finset α) (i : α) : Op α :=
  vacant i - K.t • (A.M (insert i T) i * remove i)

theorem D_apply (T : Finset α) (i : α) (p : Vec α) :
    A.D T i p = vacant i p - K.t • A.M (insert i T) i (remove i p) := rfl

theorem D_vacant (T : Finset α) (h : i ∉ S) : A.D T i (point S) = point S := by
  simp [D_apply, vacant_point h, remove_point h]

theorem D_insert (T : Finset α) (h : i ∉ S) :
    A.D T i (point (insert i S)) = -(K.t • A.M (insert i T) i (point S)) := by
  simp [D_apply, vacant_insert, remove_insert h]

theorem pair_vacant (htu : T ⊆ U) (hs : Disjoint S U) :
    (point S, point S) ∈ A.space T U := by
  induction S using Finset.induction_on with
  | empty => exact A.unit_mem T U
  | @insert j S hj ih =>
    obtain ⟨hjU,hSU⟩ := Finset.disjoint_insert_left.mp hs
    have hpair := A.Z_pair htu (ih hSU) j
    rw [A.Z_vacant (fun h => hjU (htu h)) hj (hSU.mono_right htu),
      A.Z_vacant hjU hj hSU] at hpair
    exact hpair

theorem pair_point (hi : i ∉ T) (hs : Disjoint S T) :
    (point S, A.D T i (point S)) ∈ A.space T (insert i T) := by
  by_cases h : i ∈ S
  · have hd : Disjoint (S.erase i) (insert i T) :=
      Finset.disjoint_insert_right.mpr
        ⟨Finset.notMem_erase _ _, hs.mono_left (Finset.erase_subset _ _)⟩
    have htu : T ⊆ insert i T := Finset.subset_insert _ _
    have hp := A.Z_pair htu (A.pair_vacant htu hd) i
    have hn := Finset.notMem_erase i S
    rw [A.Z_vacant hi hn (hd.mono_right htu), A.Z_taboo (Finset.mem_insert_self _ _),
      LinearMap.neg_apply, LinearMap.smul_apply, ← A.D_insert T hn, Finset.insert_erase h] at hp
    exact hp
  rw [A.D_vacant T h]
  exact A.pair_vacant (Finset.subset_insert _ _) (Finset.disjoint_insert_right.mpr ⟨h, hs⟩)

theorem stable_independent (T : Finset α) (L : Op α) :
    LinearIndependent ℝ (fun S : Live T => (point S.val, L (point S.val))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg S
  have he := congrArg (fun p : Pair α => p.1 S.val) hg
  simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, point_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Prod.fst_zero, Pi.zero_apply] at he
  simpa only [Subtype.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using he

theorem space_graph (hi : i ∉ T) :
    A.space T (insert i T) =
      Submodule.span ℝ (Set.range (fun S : Live T => (point S.val, A.D T i (point S.val)))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨S,rfl⟩
    exact A.pair_point hi S.property
  · rw [finrank_span_eq_card (stable_independent T (A.D T i))]
    exact finrank_range_le_card _

theorem space_subst (hi : i ∉ T) {u : Pair α} (hu : u ∈ A.space T (insert i T)) :
    A.D T i u.1 = u.2 := by
  rw [A.space_graph hi] at hu
  induction hu using Submodule.span_induction with
  | mem p h =>
    obtain ⟨_, rfl⟩ := h
    rfl
  | zero => exact map_zero _
  | add p q _ _ hp hq => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hp hq)
  | smul a p _ hp => exact (map_smul _ _ _).trans (congrArg (a • ·) hp)

theorem applyList_pair (htu : T ⊆ U) (l : List α) :
    (A.applyList T l (point ∅), A.applyList U l (point ∅)) ∈ A.space T U := by
  induction l with
  | nil => exact A.unit_mem _ _
  | cons j l ih => exact A.both_mem htu ih j

theorem D_applyList (hi : i ∉ T) (l : List α) :
    A.D T i (A.applyList T l (point ∅)) = A.applyList (insert i T) l (point ∅) :=
  A.space_subst hi (A.applyList_pair (Finset.subset_insert _ _) l)

theorem D_squarefree (hi : i ∉ T) (S : Finset α) :
    A.D T i (A.squarefree T S) = A.squarefree (insert i T) S :=
  A.D_applyList hi S.toList

/-- It is enough to test a linear identity on all active squarefree inputs. -/
theorem active_ext {F : Type} [AddCommGroup F] [Module ℝ F] {L R : Vec α →ₗ[ℝ] F}
    (h : ∀ S, L (A.squarefree ∅ S) = R (A.squarefree ∅ S)) (p : Vec α) :
    L p = R p := by
  have hpt (S : Finset α) : L (point S) = R (point S) := by
    have hp := A.pair_vacant (T := ∅) (U := ∅) (S := S) (by simp) (by simp)
    suffices ∀ u ∈ A.space ∅ ∅, L u.1 = R u.1 from this _ hp
    intro u hu
    induction hu using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨S',rfl⟩ := hq
      exact h S'.val
    | zero => simp
    | add p q _ _ hp hq => simp [hp, hq]
    | smul a p _ hp => simp [hp]
  rw [← point_expand p]
  simp [map_sum, hpt]

theorem D_comm (i j : α) (hij : i ≠ j) (p : Vec α) :
    A.D {j} i (A.D ∅ j p) = A.D {i} j (A.D ∅ i p) := by
  apply A.active_ext (L := (A.D {j} i).comp (A.D ∅ j)) (R := (A.D {i} j).comp (A.D ∅ i))
  intro S
  have h1 : i ∉ ({j} : Finset α) := by simp [hij]
  have h2 : j ∉ ({i} : Finset α) := by simp [Ne.symm hij]
  simp only [LinearMap.comp_apply, A.D_squarefree (Finset.notMem_empty _), Finset.insert_empty,
    A.D_squarefree h1, A.D_squarefree h2]
  rw [Finset.pair_comm]

end Operators

end

end PC005215.Finite
end

-- FiniteCone
section
namespace PC005215.Finite

noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {K : Chain α}

namespace Operators

variable (A : Operators K)

def shift (i : α) : Op α := A.X ∅ i - A.M ∅ i

theorem shift_mul (i : α) (p : Vec α) : A.shift i (A.X ∅ i p) = 0 := by
  rw [shift, LinearMap.sub_apply, sub_eq_zero]
  exact DFunLike.congr_fun (A.square ∅ i) _

def reduced (i : α) : Submodule ℝ (Pair α) :=
  Submodule.span ℝ (Set.range (fun S : Live {i} =>
    (A.squarefree {i} S.val, A.shift i (A.squarefree ∅ S.val))))

theorem into_reduced (i : α) {u : Pair α} (h : u ∈ A.space ∅ {i}) :
    (u.2, A.shift i u.1) ∈ A.reduced i := by
  induction h using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨S,rfl⟩ := hq
    change (A.squarefree {i} S.val, A.shift i (A.squarefree ∅ S.val)) ∈ _
    by_cases hi : i ∈ S.val
    · have he (T : Finset α) :
          A.squarefree T S.val = A.X T i (A.squarefree T (S.val.erase i)) := by
        simpa [Finset.insert_erase hi] using A.squarefree_insert T (Finset.notMem_erase i S.val)
      rw [he {i}, he ∅, A.shift_mul, A.zero {i} i (Finset.mem_singleton_self _)]
      exact Submodule.zero_mem _
    have hd : Disjoint S.val {i} := by simp [hi]
    exact Submodule.subset_span ⟨⟨S.val,hd⟩,rfl⟩
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, map_zero]
    exact Submodule.zero_mem _
  | add p q _ _ hp hq =>
    rw [Prod.fst_add, Prod.snd_add, map_add]
    exact Submodule.add_mem _ hp hq
  | smul a p _ hp =>
    rw [Prod.smul_fst, Prod.smul_snd, map_smul]
    exact Submodule.smul_mem _ _ hp

theorem reduced_graph (i : α) : A.reduced i =
    Submodule.span ℝ (Set.range (fun S : Live {i} => (point S.val, A.shift i (point S.val)))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨S,rfl⟩
    exact A.into_reduced i (A.pair_vacant (Finset.empty_subset _) S.property)
  · rw [finrank_span_eq_card (stable_independent {i} (A.shift i))]
    exact finrank_range_le_card _

theorem shift_delete (i : α) (p : Vec α) :
    A.shift i (A.D ∅ i p) = A.shift i p := by
  apply A.active_ext (L := (A.shift i).comp (A.D ∅ i)) (R := A.shift i)
  intro S
  have hred : ∀ q ∈ A.reduced i, A.shift i q.1 = q.2 := by
    intro q hq
    rw [A.reduced_graph] at hq
    induction hq using Submodule.span_induction with
    | mem r h =>
      obtain ⟨_,rfl⟩ := h
      rfl
    | zero => exact map_zero _
    | add r s _ _ hr hs => exact (map_add _ _ _).trans (congrArg₂ (· + ·) hr hs)
    | smul a r _ hr => exact (map_smul _ _ _).trans (congrArg (a • ·) hr)
  rw [LinearMap.comp_apply, A.D_squarefree (Finset.notMem_empty _)]
  exact hred _ (A.into_reduced i (A.paired_mem ∅ {i} ⟨S,by simp⟩))

theorem diagonal_graph (T : Finset α) :
    A.space T T =
      Submodule.span ℝ (Set.range (fun S : Live T => (point S.val, point S.val))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨S,rfl⟩
    exact A.pair_vacant (Finset.Subset.refl _) S.property
  · have hi : LinearIndependent ℝ (fun S : Live T => (point S.val, point S.val)) :=
      stable_independent T (1 : Op α)
    rw [finrank_span_eq_card hi]
    exact finrank_range_le_card _

theorem applyList_no_taboo {F : Type} [AddCommGroup F] [Module ℝ F]
    {L R : Vec α →ₗ[ℝ] F} (T : Finset α) (l : List α)
    (h : ∀ S : Finset α, Disjoint S T → L (point S) = R (point S)) :
    L (A.applyList T l (point ∅)) = R (A.applyList T l (point ∅)) := by
  have hp := A.applyList_pair (T := T) (Finset.Subset.refl T) l
  rw [A.diagonal_graph] at hp
  suffices ∀ q ∈ Submodule.span ℝ (Set.range (fun S : Live T => (point S.val, point S.val))),
      L q.1 = R q.1 from this _ hp
  intro q hq
  induction hq using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨S,rfl⟩ := hr
    exact h S.val S.property
  | zero => simp
  | add r s _ _ hr hs => simp [hr, hs]
  | smul a r _ hr => simp [hr]

theorem D_no_taboo {F : Type} [AddCommGroup F] [Module ℝ F]
    {L R : Vec α →ₗ[ℝ] F} (i : α) (p : Vec α)
    (h : ∀ S : Finset α, i ∉ S → L (point S) = R (point S)) :
    L (A.D ∅ i p) = R (A.D ∅ i p) := by
  apply A.active_ext (L := L.comp (A.D ∅ i)) (R := R.comp (A.D ∅ i))
  intro S
  simp only [LinearMap.comp_apply, A.D_squarefree (Finset.notMem_empty _)]
  exact A.applyList_no_taboo {i} S.toList (fun T ht => h T (by simpa using ht))

theorem D_idem (i : α) (p : Vec α) : A.D ∅ i (A.D ∅ i p) = A.D ∅ i p :=
  A.D_no_taboo (L := A.D ∅ i) (R := 1) i p (fun _ h => A.D_vacant ∅ h)

def Cone (p : Vec α) : Prop := 0 ≤ p ∧ ∀ i, 0 ≤ A.D ∅ i p

theorem applyList_nonneg (T : Finset α) (l : List α) : 0 ≤ A.applyList T l (point ∅) := by
  induction l with
  | nil =>
    change 0 ≤ point (∅ : Finset α)
    intro S
    simp only [Pi.zero_apply, point_apply]
    split <;> simp
  | cons j l ih => exact A.nonneg T j _ ih

theorem applyList_cone (l : List α) : A.Cone (A.applyList ∅ l (point ∅)) := by
  refine ⟨A.applyList_nonneg _ _, fun i => ?_⟩
  rw [A.D_applyList (Finset.notMem_empty _)]
  exact A.applyList_nonneg _ _

theorem D_le (T : Finset α) (i : α) {p : Vec α} (hp : 0 ≤ p) : A.D T i p ≤ p := by
  have hremove : 0 ≤ remove i p := by
    intro S
    simp only [Pi.zero_apply, remove_apply]
    split
    · exact le_rfl
    · exact hp _
  have hv : vacant i p ≤ p := by
    intro S
    simp only [vacant_apply]
    split
    · exact hp _
    · exact le_rfl
  rw [A.D_apply]
  exact le_trans (sub_le_self _ (smul_nonneg K.t_nonneg (A.M_nonneg _ _ hremove))) hv

theorem D_restrict (T : Finset α) (i j : α) {p : Vec α} (hp : 0 ≤ p) :
    A.D T i p ≤ A.D (insert j T) i p := by
  have hr : 0 ≤ remove i p := by
    intro S
    simp only [Pi.zero_apply, remove_apply]
    split
    · exact le_rfl
    · exact hp _
  rw [A.D_apply, A.D_apply, Finset.insert_comm i j T]
  apply sub_le_sub_left
  apply smul_le_smul_of_nonneg_left _ K.t_nonneg
  rw [A.M_apply, A.M_apply]
  apply add_le_add le_rfl
  exact Finset.sum_le_sum fun k _ =>
    smul_le_smul_of_nonneg_left (A.restrict _ _ _ _ hr) (K.P_nonneg _ _)

theorem cone_difference (i : α) {p : Vec α} (hp : A.Cone p) : A.Cone (p - A.D ∅ i p) := by
  refine ⟨sub_nonneg.mpr (A.D_le ∅ i hp.1), fun j => ?_⟩
  rw [map_sub, sub_nonneg]
  by_cases h : j = i
  · subst j
    exact (A.D_idem i p).le
  calc
    _ ≤ A.D {i} j (A.D ∅ i p) := A.D_restrict ∅ j i (hp.2 i)
    _ = A.D {j} i (A.D ∅ j p) := A.D_comm j i h p
    _ ≤ _ := A.D_le {j} i (hp.2 j)

def pass (i : α) (p : Vec α) := p - K.sleep • A.D ∅ i p

theorem pass_le (i : α) {p : Vec α} (hp : A.Cone p) : A.pass i p ≤ p :=
  sub_le_self _ (smul_nonneg K.sleep_pos.le (hp.2 i))

theorem pass_cone (i : α) {p : Vec α} (hp : A.Cone p) : A.Cone (A.pass i p) := by
  have hd := A.cone_difference i hp
  have he : A.pass i p = (1-K.sleep) • p + K.sleep • (p - A.D ∅ i p) := by
    unfold pass
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  have hq := sub_nonneg.mpr K.sleep_le_one
  refine ⟨add_nonneg (smul_nonneg hq hp.1) (smul_nonneg K.sleep_pos.le hd.1), fun j => ?_⟩
  rw [map_add, map_smul, map_smul]
  exact add_nonneg (smul_nonneg hq (hp.2 j)) (smul_nonneg K.sleep_pos.le (hd.2 j))

end Operators

end

end PC005215.Finite
end

-- FiniteAdd
section
namespace PC005215.Finite

noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α] {K : Chain α}

def total : Vec α →ₗ[ℝ] ℝ where
  toFun p := ∑ S, p S
  map_add' p q := by simp [Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.mul_sum]

def occupancy (w : α) : Vec α →ₗ[ℝ] ℝ where
  toFun p := ∑ S : Finset α, (if w ∈ S then (1:ℝ) else 0) * p S
  map_add' p q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring

omit [DecidableEq α] in
theorem total_def (p : Vec α) : total p = ∑ S, p S := rfl
theorem occupancy_def (w : α) (p : Vec α) :
    occupancy w p = ∑ S : Finset α, (if w ∈ S then (1:ℝ) else 0) * p S := rfl

@[simp] theorem total_point (S : Finset α) : total (point S) = 1 := by
  simp [total_def]

@[simp] theorem occupancy_point (w : α) (S : Finset α) :
    occupancy w (point S) = if w ∈ S then 1 else 0 := by
  simp [occupancy_def, mul_ite]

theorem occupancy_mono (w : α) : Monotone (occupancy w) := by
  intro p q hp
  apply Finset.sum_le_sum
  intro S _
  by_cases hw : w ∈ S <;> simp [hw, hp S]

theorem occupancy_nonneg (w : α) {p : Vec α} (hp : 0 ≤ p) : 0 ≤ occupancy w p := by
  simpa using occupancy_mono w hp

theorem occupancy_le_total (w : α) {p : Vec α} (hp : 0 ≤ p) : occupancy w p ≤ total p := by
  apply Finset.sum_le_sum
  intro S _
  by_cases hw : w ∈ S
  · simp [hw]
  · simp only [hw, ↓reduceIte, zero_mul]
    exact hp S

omit [DecidableEq α] in
theorem total_nonneg {p : Vec α} (hp : 0 ≤ p) : 0 ≤ total p :=
  Finset.sum_nonneg (fun S _ => hp S)

namespace Operators

variable (A : Operators K) {p : Vec α}

def difference (w i : α) (p : Vec α) := occupancy w (A.X ∅ i p) - occupancy w p

def gain (w i : α) (p : Vec α) :=
  occupancy w (A.Z ∅ i (A.D ∅ i p)) - occupancy w (A.D ∅ i p)

theorem gain_nonneg (w i : α) (hp : A.Cone p) : 0 ≤ A.gain w i p := by
  have hD : vacant i (A.D ∅ i p) = A.D ∅ i p :=
    A.D_no_taboo (L := vacant i) (R := 1) i p (fun _ h => vacant_point h)
  unfold gain
  rw [sub_nonneg, ← hD, ← point_expand (A.D ∅ i p)]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _ (hp.2 i S)
  by_cases hi : i ∈ S
  · have hv : vacant i (point S) = 0 := by
      simpa only [Finset.insert_erase hi] using vacant_insert i (S.erase i)
    simp [hv]
  rw [vacant_point hi, A.Z_vacant (Finset.notMem_empty _) hi (by simp)]
  by_cases hw : w ∈ S <;> simp [hw]
  split <;> simp

theorem gain_own (i : α) (p : Vec α) : A.gain i i p = total (A.D ∅ i p) := by
  apply A.D_no_taboo (L := (occupancy i).comp (A.Z ∅ i) - occupancy i) (R := total)
  intro S hs
  simp [A.Z_vacant (Finset.notMem_empty _) hs (by simp), hs]

theorem weighted_sub (f : Vec α →ₗ[ℝ] ℝ) (i : α) (p : Vec α) :
    f (A.M ∅ i p) - f p = ∑ j, K.P i j * (f (A.X ∅ j p) - f p) := by
  rw [A.M_apply]
  simp only [map_add, map_smul, map_sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have h := congrArg (fun r => r * f p) (K.normalized i)
  linarith

theorem Z_decompose (f : Vec α →ₗ[ℝ] ℝ) (i : α) (q : Vec α) :
    f (A.X ∅ i q) = K.sleep * f (A.Z ∅ i q) + (1 - K.sleep) * f (A.M ∅ i q) := by
  simp only [Z, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    Chain.t, smul_eq_mul]
  have hs := K.sleep_pos.ne'
  field_simp
  ring

theorem recurrence (w i : α) (p : Vec α) :
    A.difference w i p = K.sleep * A.gain w i p +
      ∑ j, K.P i j * A.difference w j (A.pass i p) := by
  unfold difference gain
  rw [← A.weighted_sub]
  have h := congrArg (occupancy w) (A.shift_delete i p)
  simp only [shift, LinearMap.sub_apply, map_sub] at h
  simp only [pass, map_sub, map_smul, smul_eq_mul]
  linarith [A.Z_decompose (occupancy w) i (A.D ∅ i p)]

/-- A maximum principle on the cone below p avoids summing infinite trajectory series. -/
theorem difference_nonneg (w i : α) (hp : A.Cone p) : 0 ≤ A.difference w i p := by
  let B (j : α) := {z : ℝ | ∃ q, A.Cone q ∧ q ≤ p ∧ z = -A.difference w j q}
  have hmem (j : α) : -A.difference w j p ∈ B j := ⟨p,hp,le_rfl,rfl⟩
  have hb (j : α) : BddAbove (B j) := by
    refine ⟨occupancy w p, ?_⟩
    rintro _ ⟨q,hq,hqp,rfl⟩
    have hz := occupancy_nonneg w (A.nonneg ∅ j q hq.1)
    have hle := occupancy_mono w hqp
    unfold difference
    linarith
  have hmax (j : α) : sSup (B j) ≤ ∑ k, K.P j k * sSup (B k) := by
    apply csSup_le ⟨_, hmem j⟩
    rintro _ ⟨q,hq,hqp,rfl⟩
    rw [A.recurrence, neg_add]
    have hgain := mul_nonneg K.sleep_pos.le (A.gain_nonneg w j hq)
    rw [← Finset.sum_neg_distrib]
    apply add_le_of_nonpos_of_le (neg_nonpos.mpr hgain)
    apply Finset.sum_le_sum
    intro k _
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_csSup (hb k)
      ⟨A.pass j q, A.pass_cone j hq, (A.pass_le j hq).trans hqp, rfl⟩) (K.P_nonneg j k)
  have h := K.max_principle (fun j => sSup (B j)) (fun j => Or.inr (hmax j)) i
  exact neg_nonpos.mp ((le_csSup (hb i) (hmem i)).trans h)

theorem difference_own (i : α) (hp : A.Cone p) :
    K.sleep * total (A.D ∅ i p) ≤ A.difference i i p := by
  rw [A.recurrence, A.gain_own]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ =>
    mul_nonneg (K.P_nonneg i j) (A.difference_nonneg i j (A.pass_cone i hp))))

theorem add_active (l : List α) (w i : α) :
    occupancy w (A.applyList ∅ l (point ∅)) ≤
      occupancy w (A.applyList ∅ (i :: l) (point ∅)) :=
  sub_nonneg.mp (A.difference_nonneg w i (A.applyList_cone l))

theorem add_own (l : List α) (i : α) :
    K.sleep * total (A.applyList {i} l (point ∅)) ≤
      A.difference i i (A.applyList ∅ l (point ∅)) := by
  have h := A.difference_own i (A.applyList_cone l)
  rw [A.D_applyList (Finset.notMem_empty _)] at h
  exact h

theorem append_active (l r : List α) (w : α) :
    occupancy w (A.applyList ∅ l (point ∅)) ≤ occupancy w (A.applyList ∅ (r ++ l) (point ∅)) := by
  induction r with
  | nil => exact le_rfl
  | cons i r ih => exact ih.trans (A.add_active _ w i)

theorem monotone_active {l r : List α} (h : ∀ i, l.count i ≤ r.count i) (w : α) :
    occupancy w (A.applyList ∅ l (point ∅)) ≤ occupancy w (A.applyList ∅ r (point ∅)) := by
  have he : r.Perm ((r.diff l) ++ l) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [List.count_append, List.count_diff, Nat.sub_add_cancel (h i)]
  rw [A.applyList_perm _ he]
  exact A.append_active _ _ _

theorem M_substochastic
    (hm : ∀ i (q : Vec α), 0 ≤ q → total (A.X ∅ i q) ≤ total q)
    (i : α) (hp : 0 ≤ p) : total (A.M ∅ i p) ≤ total p := by
  rw [← sub_nonpos, A.weighted_sub]
  exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos
    (K.P_nonneg i j) (sub_nonpos.mpr (hm j p hp)))

theorem harmonic_error
    (hm : ∀ i (q : Vec α), 0 ≤ q → total (A.X ∅ i q) ≤ total q)
    (w i : α) (hp : A.Cone p) :
    |A.difference w i p - ∑ j, K.P i j * A.difference w j p| ≤ total (A.D ∅ i p) := by
  unfold difference
  rw [← A.weighted_sub, sub_sub_sub_cancel_right]
  have he := congrArg (occupancy w) (A.shift_delete i p)
  simp only [shift, LinearMap.sub_apply, map_sub] at he
  rw [← he]
  have h1 := A.nonneg ∅ i _ (hp.2 i)
  have h2 := A.M_nonneg ∅ i (hp.2 i)
  have hu := (occupancy_le_total w h1).trans (hm i _ (hp.2 i))
  have hv := (occupancy_le_total w h2).trans (A.M_substochastic hm i (hp.2 i))
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (occupancy_nonneg w h2)).trans hu,
    (sub_le_self _ (occupancy_nonneg w h1)).trans hv⟩

theorem active_harmonic_error
    (hm : ∀ i (q : Vec α), 0 ≤ q → total (A.X ∅ i q) ≤ total q)
    (w i : α) (l : List α) :
    |A.difference w i (A.applyList ∅ l (point ∅)) -
      ∑ j, K.P i j * A.difference w j (A.applyList ∅ l (point ∅))| ≤
        total (A.applyList {i} l (point ∅)) := by
  have h := A.harmonic_error hm w i (A.applyList_cone l)
  rw [A.D_applyList (Finset.notMem_empty _)] at h
  exact h

end Operators

end

end PC005215.Finite
end

-- HarmonicAdd
section
namespace PC005215.Harmonic

open PC005215.Finite MeasureTheory

noncomputable section

variable {d : ℕ} {V : Finset (Site d)} {K : Chain ↥V}

/-- Fixed input estimate, prior to any randomization of the initial field.
Only the finite kernel and the deterministic unit mass increase are used. -/
theorem compare_lists (hd : 0 < d) (hP : K.P = Wired.P V)
    (A : Operators K)
    (hm : ∀ i (q : Vec ↥V), 0 ≤ q → total (A.X ∅ i q) ≤ total q)
    {l r : List ↥V} (hl : ∀ i, l.count i ≤ r.count i)
    (hadded : ∀ i, (∑ w, occupancy w (A.applyList ∅ (i :: r) (point ∅))) ≤
        (∑ w, occupancy w (A.applyList ∅ r (point ∅))) + 1)
    (n : ℕ) :
    (n : ℝ) * ((∑ i, occupancy i (A.applyList ∅ l (point ∅))) +
      K.sleep * (∑ i : ↥V, total (A.applyList {i} l (point ∅)))) ≤
      (n : ℝ) * (∑ i, occupancy i (A.applyList ∅ r (point ∅))) +
      V.card + penalty d n * (∑ i : ↥V, total (A.applyList {i} r (point ∅))) := by
  apply finite_bound hd (a := fun i w => A.difference w i (A.applyList ∅ r (point ∅)))
  · exact fun i w => A.difference_nonneg w i (A.applyList_cone r)
  · exact fun i => total_nonneg (A.applyList_nonneg _ _)
  · intro i
    simp only [Operators.difference, Finset.sum_sub_distrib]
    rw [sub_le_iff_le_add, add_comm]
    exact hadded i
  · intro i w
    rw [← hP]
    exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) (A.active_harmonic_error hm w i r))
  · intro i
    have hcmp : ∀ j, (i :: l).count j ≤ (i :: r).count j := by
      intro j
      simp only [List.count_cons]
      exact Nat.add_le_add_right (hl j) _
    have he : occupancy i (A.applyList ∅ (i::l) (point ∅)) ≤
        occupancy i (A.applyList ∅ (i::r) (point ∅)) := by
      apply A.monotone_active
      intro j
      have h' := hcmp j
      have hbeq : (fun x : ↥V => x == j) =
          (fun x : ↥V => @BEq.beq _ instBEqOfDecidableEq x j) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp
      simp only [List.count_eq_countP, hbeq] at h' ⊢
      exact h'
    change occupancy i (A.X ∅ i (A.applyList ∅ l (point ∅))) ≤
      occupancy i (A.X ∅ i (A.applyList ∅ r (point ∅))) at he
    have hown := A.add_own l i
    unfold Operators.difference at hown ⊢
    linarith only [he, hown]

/-- Apply the fixed-input estimate after a coupling of the initial fields.
The upper total can then be bounded by its initial count. -/
theorem integrate_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u v b r : Ω → ℝ} {s : ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ) (hb : Integrable b μ) (hr : Integrable r μ)
    (n : ℕ) (h : ∀ᵐ x ∂μ, (n : ℝ) * (u x + s * b x) ≤
      (n : ℝ) * v x + V.card + penalty d n * r x) :
    (n : ℝ) * ((∫ x, u x ∂μ) + s * (∫ x, b x ∂μ)) ≤
      (n : ℝ) * (∫ x, v x ∂μ) + V.card + penalty d n * (∫ x, r x ∂μ) := by
  have hle := integral_mono_ae ((hu.add (hb.const_mul s)).const_mul (n : ℝ))
      (((hv.const_mul (n : ℝ)).add (integrable_const (V.card : ℝ))).add
      (hr.const_mul (penalty d n))) h
  rw [integral_const_mul] at hle
  simp only [Pi.add_apply] at hle
  have hva : Integrable (fun x => (n : ℝ) * v x + V.card) μ :=
    (hv.const_mul (n : ℝ)).add (integrable_const (V.card : ℝ))
  rw [integral_add hu (hb.const_mul s),
    integral_add hva (hr.const_mul (penalty d n))] at hle
  rw [integral_add (hv.const_mul (n : ℝ)) (integrable_const (V.card : ℝ))] at hle
  simpa only [integral_const_mul, integral_const, probReal_univ, one_smul] using hle

end
end PC005215.Harmonic
end

-- Fresh
section
open MeasureTheory ProbabilityTheory
namespace PC005215.Fresh

variable {α β : Type} [MeasurableSpace β]

abbrev Tape (α β : Type) := α × ℕ → β

def past (v : α → ℕ) : Set (α × ℕ) := {j | j.2 < v j.1}

def index (v : α → ℕ) (j : α × ℕ) : α × ℕ := (j.1, v j.1 + j.2)

def tail (v : α → ℕ) (τ : Tape α β) : Tape α β := fun j => τ (index v j)

def block (v : α → ℕ) (τ : Tape α β) : past v → β := fun j => τ j

def Reads (v : α → ℕ) (E : Set (Tape α β)) : Prop :=
  ∀ τ ∈ E, ∀ τ', (∀ x k, k < v x → τ' (x,k) = τ (x,k)) → τ' ∈ E

noncomputable def law (α : Type) (μ : Measure β) : Measure (Tape α β) :=
  Measure.infinitePi fun _ => μ

instance (μ : Measure β) [IsProbabilityMeasure μ] : IsProbabilityMeasure (law α μ) := by
  unfold law
  infer_instance

theorem index_injective (v : α → ℕ) : Function.Injective (index v) := by
  rintro ⟨x,k⟩ ⟨y,l⟩ h
  simp only [index, Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  exact Prod.ext rfl (Nat.add_left_cancel h)

@[fun_prop] theorem measurable_tail (v : α → ℕ) :
    Measurable (tail (β := β) v) :=
  Measurable.of_eval fun j => measurable_pi_apply (index v j)

@[fun_prop] theorem measurable_block (v : α → ℕ) :
    Measurable (block (β := β) v) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

variable (μ : Measure β) [IsProbabilityMeasure μ]

theorem map_tail (v : α → ℕ) : (law α μ).map (tail v) = law α μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => μ) (index_injective v)

theorem indep_block_tail (v : α → ℕ) :
    IndepFun (block v) (tail v) (law α μ) := by
  have hi : iIndepFun (fun j (τ : Tape α β) => τ j) (law α μ) :=
    iIndepFun_infinitePi (P := fun _ => μ) (X := fun _ x => x) (fun _ => measurable_id)
  have hp := hi.indepFun_set (past v) (past v)ᶜ disjoint_compl_right
    (fun j => measurable_pi_apply j)
  let g (t : (↑((past v)ᶜ : Set (α × ℕ))) → β) : Tape α β :=
    fun j => t ⟨index v j, Nat.not_lt.mpr (Nat.le_add_right _ _)⟩
  exact hp.comp measurable_id (show Measurable g from
    Measurable.of_eval fun j => measurable_pi_apply _)

theorem block_inter_tail {v : α → ℕ} {U : Set (past v → β)} {B : Set (Tape α β)}
    (hu : MeasurableSet U) (hb : MeasurableSet B) :
    law α μ (block v ⁻¹' U ∩ tail v ⁻¹' B) =
      law α μ (block v ⁻¹' U) * law α μ B := by
  have eq : law α μ (tail v ⁻¹' B) = law α μ B := by
    rw [← Measure.map_apply (measurable_tail v) hb, map_tail]
  rw [(indep_block_tail μ v).measure_inter_preimage_eq_mul _ _ hu hb, eq]


variable [Countable β] [MeasurableSingletonClass β]

theorem Reads.block_event {v : α → ℕ} {E : Set (Tape α β)} (h : Reads v E)
    (hf : (past v).Finite) :
    ∃ U : Set (past v → β), MeasurableSet U ∧ block v ⁻¹' U = E := by
  let := hf.fintype
  refine ⟨block v '' E, (Set.to_countable _).measurableSet, ?_⟩
  ext τ
  constructor
  · rintro ⟨τ',hτ',he⟩
    apply h τ' hτ' τ
    intro x k hk
    exact (congrFun he ⟨(x,k),hk⟩).symm
  · intro hτ
    exact ⟨τ,hτ,rfl⟩

theorem Reads.measurableSet {v : α → ℕ} {E : Set (Tape α β)} (h : Reads v E)
    (hf : (past v).Finite) : MeasurableSet E := by
  obtain ⟨U,hU,rfl⟩ := h.block_event hf
  exact hU.preimage (measurable_block v)

theorem Reads.inter_tail {v : α → ℕ} {E B : Set (Tape α β)} (h : Reads v E)
    (hf : (past v).Finite) (hb : MeasurableSet B) :
    law α μ (E ∩ tail v ⁻¹' B) = law α μ E * law α μ B := by
  obtain ⟨U,hU,rfl⟩ := h.block_event hf
  exact block_inter_tail μ hU hb


/-- Each branch records a finite set of revealed instructions.
Branches can omit a failure event. -/
structure Stop (α β ι : Type) where
  cut : ι → α → ℕ
  event : ι → Set (Tape α β)
  finite : ∀ i, (past (cut i)).Finite
  reads : ∀ i, Reads (cut i) (event i)
  disjoint : ∀ ⦃i j⦄, i ≠ j → Disjoint (event i) (event j)

namespace Stop
variable {ι κ : Type} (S : Stop α β ι)

def post (B : ι → Set (Tape α β)) : Set (Tape α β) :=
  ⋃ i, S.event i ∩ tail (S.cut i) ⁻¹' B i

theorem measurable_event (i : ι) : MeasurableSet (S.event i) :=
  (S.reads i).measurableSet (S.finite i)

variable [Countable ι]

theorem measurable_post {B : ι → Set (Tape α β)} (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (S.post B) :=
  MeasurableSet.iUnion fun i =>
    (S.measurable_event i).inter ((hB i).preimage (measurable_tail _))

theorem measure_post {B : ι → Set (Tape α β)} (hB : ∀ i, MeasurableSet (B i)) :
    law α μ (S.post B) = ∑' i, law α μ (S.event i) * law α μ (B i) := by
  unfold post
  rw [measure_iUnion (fun i j hij => (S.disjoint hij).mono Set.inter_subset_left
    Set.inter_subset_left) (fun i =>
      (S.measurable_event i).inter ((hB i).preimage (measurable_tail _)))]
  exact tsum_congr fun i => (S.reads i).inter_tail μ (S.finite i) (hB i)

theorem measure_post_const {B : Set (Tape α β)} (hB : MeasurableSet B) :
    law α μ (S.post (fun _ => B)) = law α μ (⋃ i, S.event i) * law α μ B := by
  rw [S.measure_post μ (fun _ => hB), ENNReal.tsum_mul_right,
    measure_iUnion (fun _ _ h => S.disjoint h) S.measurable_event]

/-- A second experiment can depend on the first observed branch. -/
def bind (T : ι → Stop α β κ) : Stop α β (ι × κ) where
  cut ij := S.cut ij.1 + (T ij.1).cut ij.2
  event ij := S.event ij.1 ∩ tail (S.cut ij.1) ⁻¹' (T ij.1).event ij.2
  finite := by
    rintro ⟨i,j⟩
    apply ((S.finite i).union (((T i).finite j).image (index (S.cut i)))).subset
    rintro ⟨x,k⟩ hk
    change k < S.cut i x + (T i).cut j x at hk
    by_cases h : k < S.cut i x
    · exact Or.inl h
    · exact Or.inr ⟨(x,k - S.cut i x), show k - S.cut i x < (T i).cut j x by omega,
        Prod.ext rfl (Nat.add_sub_of_le (le_of_not_gt h))⟩
  reads := by
    rintro ⟨i,j⟩ τ ⟨he,hf⟩ τ' h
    constructor
    · exact S.reads i τ he τ' (fun x k hk =>
        h x k (lt_of_lt_of_le hk (Nat.le_add_right _ _)))
    · apply (T i).reads j (tail (S.cut i) τ) hf (tail (S.cut i) τ')
      exact fun x k hk => h x (S.cut i x + k) (Nat.add_lt_add_left hk _)
  disjoint := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    by_cases hi : i = i'
    · subst i'
      have hj : j ≠ j' := fun e => h (congrArg (Prod.mk i) e)
      exact Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp ((T i).disjoint hj) h₁.2 h₂.2
    · exact (S.disjoint hi).mono Set.inter_subset_left Set.inter_subset_left

end Stop

omit [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] in
theorem tail_add (v w : α → ℕ) (τ : Tape α β) :
    tail (v + w) τ = tail w (tail v τ) := by
  ext j
  simp [tail, index, Nat.add_assoc]

end PC005215.Fresh
end

-- FreshStop
section
open MeasureTheory
open scoped NNReal
namespace PC005215.Fresh

variable {d : ℕ} {D : Set (Site d)} {c : Site d → Cell}
    {τ τ' : Stacks d} {xs : List (Site d)} {s t : State d}
    {P : State d → Stacks d → Prop} {B : Set (Stacks d)}

/-- The mark can inspect the terminal state and all consumed instructions. -/
def Adapted (P : State d → Stacks d → Prop) : Prop :=
  ∀ s τ, P s τ → ∀ τ', (∀ x k, k < s.used x → τ' (x,k) = τ (x,k)) → P s τ'

def HasUnique (D : Set (Site d)) (c : Site d → Cell) : Prop :=
  ∀ {τ : Stacks d} {xs ys : List (Site d)} {s t : State d},
    run D τ xs ⟨c, fun _ => 0⟩ = some s → run D τ ys ⟨c, fun _ => 0⟩ = some t →
    (∀ x ∈ D, ¬ (s.cells x).ready) → (∀ x ∈ D, ¬ (t.cells x).ready) → s.used = t.used

def history (D : Set (Site d)) (c : Site d → Cell) (P : State d → Stacks d → Prop) :
    Set (Stacks d) :=
  {τ | ∃ xs s, run D τ xs ⟨c, fun _ => 0⟩ = some s ∧
    (∀ x ∈ D, ¬ (s.cells x).ready) ∧ P s τ}

def withTail (D : Set (Site d)) (c : Site d → Cell) (P : State d → Stacks d → Prop)
    (B : Set (Stacks d)) : Set (Stacks d) :=
  {τ | ∃ xs s, run D τ xs ⟨c, fun _ => 0⟩ = some s ∧
    (∀ x ∈ D, ¬ (s.cells x).ready) ∧ P s τ ∧ tail s.used τ ∈ B}

theorem active_unique (D : Set (Site d)) (η : InitialConfig d) :
    HasUnique D (fun x => .active (η x)) := by
  intro τ xs ys s t hs ht hs' ht'
  have hs₁ : Stabilizes D τ η xs := ⟨s,hs,hs'⟩
  have ht₁ : Stabilizes D τ η ys := ⟨t,ht,ht'⟩
  funext x
  simp only [run_used_count hs x, run_used_count ht x, hs₁.count_eq ht₁ x]

theorem replay_prefix (hr : run D τ xs s = some t)
    (he : ∀ x k, k < t.used x → τ' (x,k) = τ (x,k)) :
    run D τ' xs s = some t := by
  induction xs generalizing s with
  | nil => exact hr
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨u,hu,ht⟩ := hr
    have hk : s.used x < t.used x := by
      rw [run_used_count ht x, (topple_spec hu).2.2.1, Function.update_self]
      omega
    refine ⟨u, ?_, ih ht⟩
    unfold topple at hu ⊢
    rw [he x _ hk]
    exact hu

abbrev Counts (d : ℕ) :=
  Set.range (fun xs : List (Site d) => fun x => xs.count x)

instance : Countable (Counts d) := (Set.countable_range _).to_subtype

theorem finite_past (v : Counts d) : (past v.val).Finite := by
  obtain ⟨v,xs,rfl⟩ := v
  apply (xs.toFinset.finite_toSet.prod (Finset.range xs.length).finite_toSet).subset
  rintro ⟨x,k⟩ hk
  change k < xs.count x at hk
  exact ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (Nat.zero_lt_of_lt hk)),
    Finset.mem_range.mpr (lt_of_lt_of_le hk List.count_le_length)⟩

def stabilization (hu : HasUnique D c) (hp : Adapted P) :
    Stop (Site d) (Instruction d) (Counts d) where
  cut := Subtype.val
  event v := history D c (fun s τ => s.used = v.val ∧ P s τ)
  finite := finite_past
  reads := by
    rintro v τ ⟨xs,s,hr,hs,hv,hP⟩ τ' he
    rw [← hv] at he
    exact ⟨xs,s,replay_prefix hr he,hs,hv,hp s τ hP τ' he⟩
  disjoint := by
    intro v w h
    apply Set.disjoint_left.mpr
    rintro τ ⟨xs,s,hr,hs,hv,_⟩ ⟨ys,t,hr',ht,hw,_⟩
    exact h (Subtype.ext (hv.symm.trans ((hu hr hr' hs ht).trans hw)))

theorem history_eq (hu : HasUnique D c) (hp : Adapted P) :
    history D c P = ⋃ v, (stabilization hu hp).event v := by
  ext τ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨xs,s,hr,hs,hP⟩
    have hv : s.used ∈ Counts d := ⟨xs, funext fun x => by
      simp [run_used_count hr x]⟩
    exact ⟨⟨s.used,hv⟩,xs,s,hr,hs,rfl,hP⟩
  · rintro ⟨v,xs,s,hr,hs,_,hP⟩
    exact ⟨xs,s,hr,hs,hP⟩

theorem withTail_eq (hu : HasUnique D c) (hp : Adapted P) (B : Set (Stacks d)) :
    withTail D c P B = (stabilization hu hp).post (fun _ => B) := by
  ext τ
  simp only [Stop.post, Set.mem_iUnion]
  constructor
  · rintro ⟨xs,s,hr,hs,hP,hB⟩
    have hv : s.used ∈ Counts d := ⟨xs, funext fun x => by
      simp [run_used_count hr x]⟩
    exact ⟨⟨s.used,hv⟩,⟨xs,s,hr,hs,rfl,hP⟩,hB⟩
  · rintro ⟨v,⟨xs,s,hr,hs,hv,hP⟩,hB⟩
    exact ⟨xs,s,hr,hs,hP,by rw [hv]; exact hB⟩

theorem measurable_history (hu : HasUnique D c) (hp : Adapted P) :
    MeasurableSet (history D c P) := by
  rw [history_eq hu hp]
  exact MeasurableSet.iUnion (stabilization hu hp).measurable_event

theorem measurable_withTail (hu : HasUnique D c) (hp : Adapted P) (hb : MeasurableSet B) :
    MeasurableSet (withTail D c P B) := by
  rw [withTail_eq hu hp]
  exact (stabilization hu hp).measurable_post (fun _ => hb)

theorem measure_withTail (hd : 0 < d) (rate : ℝ≥0) (hu : HasUnique D c) (hp : Adapted P)
    (hb : MeasurableSet B) :
    stackLaw hd rate (withTail D c P B) = stackLaw hd rate (history D c P) * stackLaw hd rate B := by
  rw [withTail_eq hu hp, history_eq hu hp]
  exact (stabilization hu hp).measure_post_const (instructionPMF hd rate).toMeasure hb

theorem active_history_one (hd : 0 < d) (rate : ℝ≥0) (V : Finset (Site d))
    (η : InitialConfig d) :
    stackLaw hd rate (history V (fun x => .active (η x)) (fun _ _ => True)) = 1 := by
  rw [← prob_compl_eq_zero_iff (measurable_history (active_unique V η) (fun _ _ _ _ _ => trivial)), ← mem_ae_iff]
  filter_upwards [ae_fair hd rate] with τ hf
  obtain ⟨xs,s,hr,hs⟩ := hf.exists_stabilizing hd V η
  exact ⟨xs,s,hr,hs,trivial⟩

end PC005215.Fresh
end

-- WiredRun
section
namespace PC005215.Finite.Wired

variable {d : ℕ} {D : Set (Site d)} {c : Site d → Cell} {τ : Stacks d}
    {xs ys : List (Site d)} {s t : State d} {x : Site d}

theorem receive_plus (b : Cell) (m n : ℕ) :
    b.receiveN (m+n) = (b.receiveN m).receiveN n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, Cell.receiveN_succ, ih, Cell.receiveN_succ]

def Valid (D : Set (Site d)) (τ : Stacks d) (c : Site d → Cell) (s : State d) : Prop :=
  ∀ x ∈ D, localRun τ x (s.used x) ((c x).receiveN (incoming τ s.used x)) = some (s.cells x)

theorem valid_start : Valid D τ c ⟨c, fun _ => 0⟩ := by
  intro x _
  simp [incoming, jumpCount, localRun]

theorem Valid.next (hs : Valid D τ c s)
    (h : topple D τ s x = some t) : Valid D τ c t := by
  obtain ⟨hx, _, hu, hstep, hother⟩ := topple_spec h
  intro y hy
  rw [hu, incoming_update]
  by_cases e : y = x
  · subst y
    simp only [Function.update_self, delivery_self, Nat.add_zero, localRun, hs x hx]
    exact hstep
  rw [Function.update_of_ne e, receive_plus, hother y hy e]
  have hmove (k : ℕ) := localRun_receiveN (hs y hy) k
  cases τ (x, s.used x) with
  | none => exact hmove 0
  | some p =>
    obtain ⟨i,b⟩ := p
    by_cases a : neighbor x i b = y
    · simpa [delivery, a] using hmove 1
    · simpa [delivery, a] using hmove 0

theorem Valid.multi (hs : Valid D τ c s)
    (h : run D τ xs s = some t) : Valid D τ c t := by
  induction xs generalizing s with
  | nil => simp [run] at h; exact h ▸ hs
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hut⟩ := h
    exact ih (hs.next hu) hut

theorem Valid.least (ht : Valid D τ c t)
    (ht' : ∀ y ∈ D, ¬ (t.cells y).ready) {u : State d} (hs : Valid D τ c s)
    (hle : s.used ≤ t.used) (h : run D τ xs s = some u) : u.used ≤ t.used := by
  induction xs generalizing s with
  | nil => simp [run] at h; exact h ▸ hle
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,hu⟩ := h
    apply ih (hs.next hv) _ hu
    obtain ⟨hx,hr,hused,_⟩ := topple_spec hv
    intro y
    rw [hused]
    by_cases he : y = x
    · subst y
      rw [Function.update_self]
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_ne (hle x)
      intro eq
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (incoming_mono τ hle x)
      have hv' := ht x hx
      rw [hm, receive_plus, ← eq, localRun_receiveN (hs x hx) m] at hv'
      exact ht' x hx (Option.some.inj hv' ▸ Cell.ready_receiveN hr m)
    rw [Function.update_of_ne he]
    exact hle y

theorem unique (hs : run D τ xs ⟨c, fun _ => 0⟩ = some s)
    (ht : run D τ ys ⟨c, fun _ => 0⟩ = some t)
    (hs' : ∀ x ∈ D, ¬ (s.cells x).ready) (ht' : ∀ x ∈ D, ¬ (t.cells x).ready) :
    s.used = t.used := by
  exact le_antisymm ((valid_start.multi ht).least ht' valid_start (fun _ => Nat.zero_le _) hs)
    ((valid_start.multi hs).least hs' valid_start (fun _ => Nat.zero_le _) ht)

theorem same_cells (hs : run D τ xs ⟨c, fun _ => 0⟩ = some s)
    (ht : run D τ ys ⟨c, fun _ => 0⟩ = some t) (he : s.used = t.used)
    (x : Site d) (hx : x ∈ D) : s.cells x = t.cells x := by
  have h := valid_start.multi hs x hx
  rw [he, valid_start.multi ht x hx] at h
  exact (Option.some.inj h).symm

end PC005215.Finite.Wired
end

-- WiredTail
section
namespace PC005215.Finite.Wired

variable {d : ℕ}

theorem tail_topple (D : Set (Site d)) (τ : Stacks d) (x : Site d)
    (v : Site d → ℕ) (s : State d) :
    topple D τ ⟨s.cells, v + s.used⟩ x =
      (topple D (Fresh.tail v τ) s x).map (fun t => ⟨t.cells, v + t.used⟩) := by
  have huv : Function.update (v + s.used) x (v x + s.used x + 1) =
      v + Function.update s.used x (s.used x + 1) := by
    funext y
    by_cases hy : y = x
    · subst y
      simp [Nat.add_assoc]
    · simp [Function.update_of_ne hy]
  unfold topple
  by_cases hx : x ∈ D
  · simp only [hx, ↓reduceIte, huv, Fresh.tail, Fresh.index, Pi.add_apply]
    cases s.cells x with
    | sleeping => rfl
    | active n => cases n <;> rfl
  · simp [hx]

theorem tail_run (D : Set (Site d)) (τ : Stacks d) (xs : List (Site d))
    (v : Site d → ℕ) (s : State d) :
    run D τ xs ⟨s.cells, v + s.used⟩ =
      (run D (Fresh.tail v τ) xs s).map (fun t => ⟨t.cells, v + t.used⟩) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [run, tail_topple, run]
    cases topple D (Fresh.tail v τ) s x with
    | none => rfl
    | some u => exact ih u

end PC005215.Finite.Wired
end

-- WiredLift
section
namespace PC005215.Finite.Wired

variable {d : ℕ} {D : Set (Site d)} {c : Site d → Cell} {τ : Stacks d}
    {xs ys : List (Site d)} {s t : State d} {x : Site d}

def push (x : Site d) (c : Site d → Cell) : Site d → Cell :=
  Function.update c x (c x).receive

@[simp] theorem push_here (x : Site d) (c : Site d → Cell) :
    push x c x = (c x).receive := Function.update_self _ _ _

theorem push_else {x y : Site d} (h : y ≠ x) (c : Site d → Cell) :
    push x c y = c y := Function.update_of_ne h _ _

theorem push_comm (x y : Site d) (c : Site d → Cell) :
    push x (push y c) = push y (push x c) := by
  by_cases h : x = y
  · rw [h]
  ext z
  by_cases hx : z = x
  · subst z; rw [push_here, push_else h, push_else h, push_here]
  by_cases hy : z = y
  · subst z; rw [push_here, push_else (Ne.symm h), push_else (Ne.symm h), push_here]
  rw [push_else hx, push_else hy, push_else hy, push_else hx]

theorem topple_push (h : topple D τ s x = some t) (i : Site d) :
    topple D τ ⟨push i s.cells, s.used⟩ x = some ⟨push i t.cells, t.used⟩ := by
  classical
  obtain ⟨hx,hr,_,_⟩ := topple_spec h
  cases hcx : s.cells x with
  | sleeping => rw [hcx] at hr; cases hr
  | active n =>
    cases n with
    | zero => rw [hcx] at hr; cases hr
    | succ n =>
      unfold topple at h ⊢
      cases hi : τ (x, s.used x) with
      | none =>
        simp only [hx, hcx, hi, ↓reduceIte, Option.some.injEq] at h
        subst t
        by_cases e : x = i
        · subst i
          cases n <;> simp [push, hcx, Cell.receive, hx]
        · by_cases hn : n = 0
          · simp [hx, push_else e, hcx, hn]
            simp [push, Ne.symm e, Function.update_comm e]
          · simp [hx, push_else e, hcx, hn]
      | some u =>
        obtain ⟨a,b⟩ := u
        simp only [hx, hcx, hi, ↓reduceIte, Option.some.injEq] at h
        subst t
        have e0 : Function.update (push i s.cells) x
            (Cell.active (if x = i then n+1 else n)) =
            push i (Function.update s.cells x (Cell.active n)) := by
          by_cases e : x = i
          · subst i; simp [push, Cell.receive]
          · simp [push, e, Ne.symm e, Function.update_comm e]
        by_cases e : x = i
        · subst i
          simp only [ite_true] at e0
          simp only [hx, ↓reduceIte, push_here, hcx, Cell.receive, e0, Option.some.injEq]
          split
          · exact congrArg (fun f => State.mk f _) (push_comm _ _ _)
          · rfl
        · simp only [e, ↓reduceIte] at e0
          simp only [hx, ↓reduceIte, push_else e, hcx, e0, Option.some.injEq]
          split
          · exact congrArg (fun f => State.mk f _) (push_comm _ _ _)
          · rfl

theorem run_push (h : run D τ xs s = some t) (i : Site d) :
    run D τ xs ⟨push i s.cells, s.used⟩ = some ⟨push i t.cells, t.used⟩ := by
  induction xs generalizing s with
  | nil => simp [run] at h; subst t; rfl
  | cons x xs ih =>
    simp only [run, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u,hu,ht⟩ := h
    exact ⟨_, topple_push hu i, ih ht⟩

theorem outside (h : run D τ xs s = some t) (hx : x ∉ D) :
    t.cells x = s.cells x := by
  induction xs generalizing s with
  | nil => simp [run] at h; subst t; rfl
  | cons y ys ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,ht⟩ := h
    rw [ih ht]
    have hy := (topple_spec hu).1
    have hn : x ≠ y := fun h => hx (h ▸ hy)
    unfold topple at hu
    simp only [hy, ↓reduceIte] at hu
    cases hc : s.cells y with
    | sleeping => simp [hc] at hu
    | active n =>
      cases n with
      | zero => simp [hc] at hu
      | succ n =>
        cases he : τ (y, s.used y) with
        | none =>
          simp only [hc, he, Option.some.injEq] at hu
          subst u
          split <;> simp [hn]
        | some p =>
          obtain ⟨a,b⟩ := p
          simp only [hc, he, Option.some.injEq] at hu
          subst u
          by_cases hz : neighbor y a b ∈ D
          · have hne : x ≠ neighbor y a b := fun h => hx (h ▸ hz)
            simp [hz, hne, hn]
          · simp [hz, hn]

variable {V : Finset (Site d)}

theorem finish {v : Site d → ℕ}
    (hb : ∀ l u, run V τ l s = some u → u.used ≤ v) :
    ∃ l u, run V τ l s = some u ∧ ∀ x ∈ V, ¬ (u.cells x).ready := by
  classical
  let P : ℕ → Prop := fun n => ∃ l u, run V τ l s = some u ∧ (∑ x ∈ V, u.used x) = n
  have h0 : P (∑ x ∈ V, s.used x) := ⟨[],s,rfl,rfl⟩
  have hmax : ∀ n, P n → n ≤ ∑ x ∈ V, v x := by
    rintro n ⟨l,u,hl,rfl⟩
    exact Finset.sum_le_sum (fun x _ => hb _ _ hl x)
  obtain ⟨l,u,hl,hm⟩ := Nat.findGreatest_spec (hmax _ h0) h0
  refine ⟨l,u,hl,?_⟩
  intro x hx hr
  obtain ⟨w,hw⟩ := topple_exists (D := V) (τ := τ) hx hr
  have hp : P (∑ y ∈ V, w.used y) := ⟨l ++ [x], w,
    by simp [run_append,hl,run,hw],rfl⟩
  have hh := Nat.le_findGreatest (hmax _ hp) hp
  have hlt : (∑ y ∈ V, u.used y) < ∑ y ∈ V, w.used y := by
    rw [(topple_spec hw).2.2.1]
    apply Finset.sum_lt_sum
    · intro y _
      by_cases e : y = x <;> simp [e]
    · exact ⟨x,hx,by simp⟩
  rw [hm] at hlt
  exact hlt.not_ge hh

theorem finish_before_push {i : Site d}
    (ht : run V τ ys ⟨push i c, fun _ => 0⟩ = some t)
    (ht' : ∀ x ∈ V, ¬ (t.cells x).ready) :
    ∃ l u, run V τ l ⟨c, fun _ => 0⟩ = some u ∧ ∀ x ∈ V, ¬ (u.cells x).ready := by
  apply finish (v := t.used)
  intro l u hl
  have h := (valid_start.multi ht).least ht' valid_start (fun _ => Nat.zero_le _) (run_push hl i)
  exact h

theorem continue_run (ht : run V τ ys ⟨c, fun _ => 0⟩ = some t)
    (ht' : ∀ x ∈ V, ¬ (t.cells x).ready)
    (hs : run V τ xs ⟨c, fun _ => 0⟩ = some s) :
    ∃ l, run V τ l s = some t := by
  have hn : ∀ l u, run V τ l s = some u → u.used ≤ t.used := by
    intro l u hl
    exact (valid_start.multi ht).least ht' valid_start (fun _ => Nat.zero_le _)
      (xs := xs ++ l) (by rw [run_append,hs]; exact hl)
  obtain ⟨l,u,hl,hu⟩ := finish hn
  have hall : run V τ (xs ++ l) ⟨c, fun _ => 0⟩ = some u := by
    rw [run_append,hs]; exact hl
  have he := unique hall ht hu ht'
  have hc : u.cells = t.cells := by
    funext y
    by_cases hy : y ∈ (V : Set (Site d))
    · exact same_cells hall ht he y hy
    · exact (outside hall hy).trans (outside ht hy).symm
  have hut : u = t := by cases u; cases t; simp_all only
  exact ⟨l, hut ▸ hl⟩

end PC005215.Finite.Wired
end

-- WiredLaw
section
open scoped NNReal ENNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} (hd : 0 < d) (D : Finset (Site d)) (s : ℝ≥0) (hs : 0 < s)

theorem sleep_formula : (chain hd D s hs).sleep = (s : ℝ) / (1 + (s : ℝ)) := rfl

theorem t_formula : (chain hd D s hs).t = (s : ℝ)⁻¹ := by
  rw [Chain.t, sleep_formula]
  field_simp
  ring

theorem instruction_none : (instructionPMF hd s none).toReal = (chain hd D s hs).sleep := by
  rw [sleep_formula, instructionPMF, PMF.normalize_apply, instructionWeight_total]
  simp [instructionWeight, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv]
  field_simp
  ring

theorem instruction_some (u : Direction d) :
    (instructionPMF hd s (some u)).toReal = (1 - (chain hd D s hs).sleep) * prob d := by
  rw [sleep_formula, instructionPMF, PMF.normalize_apply, instructionWeight_total]
  simp [instructionWeight, prob, ENNReal.toReal_mul, ENNReal.toReal_add, ENNReal.toReal_inv]
  field_simp
  ring_nf
  simp

def jump (X : ↥D → Op ↥D) (i : ↥D) (u : Direction d) : Op ↥D :=
  if h : step D i u ∈ D then X ⟨step D i u, h⟩ else 1

theorem jump_average (X : ↥D → Op ↥D) (i : ↥D) :
    (∑ u : Direction d, prob d • jump D X i u) = weighted (P D) (exit D) X i := by
  simp only [weighted, exit, P, Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := ↥D)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold jump
  by_cases h : step D i u ∈ D
  · rw [dite_eq_left h, ite_eq_left h, zero_smul, zero_add]
    rw [Finset.sum_eq_single (⟨step D i u, h⟩ : ↥D)]
    · simp
    · intro j _ hj
      have hne : step D i u ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [hne]
    · simp
  · rw [dite_eq_right h, ite_eq_right h]
    symm
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro j _
    have hne : step D i u ≠ j.val := fun he => h (he.symm ▸ j.property)
    simp [hne]

theorem jump_average_apply (X : ↥D → Op ↥D) (i : ↥D) (q : Vec ↥D) :
    (∑ u : Direction d, prob d • jump D X i u q) = weighted (P D) (exit D) X i q := by
  rw [← jump_average]
  simp [LinearMap.sum_apply]

theorem instruction_split (X : ↥D → Op ↥D) (i : ↥D) (p q : Vec ↥D) :
    (∑ u : Instruction d, (instructionPMF hd s u).toReal •
      (match u with
       | none => p
       | some v => jump D X i v q)) =
    (chain hd D s hs).sleep • p + (1 - (chain hd D s hs).sleep) •
      weighted (chain hd D s hs).P (chain hd D s hs).exit X i q := by
  rw [Fintype.sum_option]
  simp only [instruction_none hd D s hs, instruction_some hd D s hs, mul_smul]
  change _ = _ + _ • weighted (P D) (exit D) X i q
  rw [← jump_average_apply, Finset.smul_sum]

end

end PC005215.Finite.Wired
end

-- FreshRounds
section
open MeasureTheory
open scoped NNReal ENNReal
namespace PC005215.Fresh

variable {d : ℕ}

theorem unique (D : Set (Site d)) (c : Site d → Cell) : HasUnique D c :=
  fun hs ht hs' ht' => Finite.Wired.unique hs ht hs' ht'

/-- A prescribed observation of one stabilization. The mark sees
local instruction numbers starting at zero in this round. -/
structure Round (d : ℕ) where
  domain : Set (Site d)
  cells : Site d → Cell
  mark : State d → Stacks d → Prop
  adapted : Adapted mark

def Round.event (q : Round d) := history q.domain q.cells q.mark

/-- Every round uses the original tape at its current cumulative counts.
The last test accepts an arbitrary event of the unused stacks. -/
def joined (τ : Stacks d) (B : Set (Stacks d)) (v : Site d → ℕ) :
    List (Round d) → Prop
  | [] => tail v τ ∈ B
  | q :: qs => ∃ (xs : List (Site d)) (s : State d),
      run q.domain τ xs ⟨q.cells,v⟩ = some ⟨s.cells,v + s.used⟩ ∧
      (∀ x ∈ q.domain, ¬ (s.cells x).ready) ∧
      q.mark s (tail v τ) ∧ joined τ B (v + s.used) qs

theorem tail_zero (τ : Stacks d) : tail 0 τ = τ := by
  funext j
  simp [tail, index]

theorem shifted_run_iff {D : Set (Site d)} {τ : Stacks d} {xs : List (Site d)}
    {c : Site d → Cell} {v : Site d → ℕ} {s : State d} :
    run D τ xs ⟨c,v⟩ = some ⟨s.cells,v+s.used⟩ ↔
      run D (tail v τ) xs ⟨c, 0⟩ = some s := by
  have h := Finite.Wired.tail_run D τ xs v ⟨c,0⟩
  simp only [add_zero] at h
  rw [h]
  cases run D (tail v τ) xs ⟨c,0⟩ with
  | none => simp
  | some u =>
    cases s
    cases u
    simp

theorem joined_shift (τ : Stacks d) (B : Set (Stacks d)) (v w : Site d → ℕ)
    (qs : List (Round d)) :
    joined τ B (v+w) qs ↔ joined (tail v τ) B w qs := by
  induction qs generalizing w with
  | nil => simp only [joined, tail_add v w]
  | cons q qs ih =>
    simp only [joined, shifted_run_iff, tail_add v w]
    simp only [add_assoc, ih]

theorem joined_cons (B : Set (Stacks d)) (q : Round d) (qs : List (Round d)) :
    {τ | joined τ B 0 (q :: qs)} =
      withTail q.domain q.cells q.mark {τ | joined τ B 0 qs} := by
  ext τ
  simp only [Set.mem_ofPred_eq, joined, withTail, zero_add, tail_zero]
  have h (w : Site d → ℕ) : joined τ B w qs ↔ joined (tail w τ) B 0 qs := by
    simpa only [add_zero] using joined_shift τ B w 0 qs
  simp only [h]
  rfl

theorem measurable_joined {B : Set (Stacks d)} (hb : MeasurableSet B)
    (qs : List (Round d)) : MeasurableSet {τ | joined τ B 0 qs} := by
  induction qs with
  | nil => simpa only [joined, tail_zero, Set.ofPred_mem_eq] using hb
  | cons q qs ih =>
    rw [joined_cons]
    exact measurable_withTail (unique _ _) q.adapted ih

/-- The probability of any fixed observed path factors into independent
rounds and the probability of the final suffix test. -/
theorem measure_joined (hd : 0 < d) (rate : ℝ≥0) {B : Set (Stacks d)}
    (hb : MeasurableSet B) (qs : List (Round d)) :
    stackLaw hd rate {τ | joined τ B 0 qs} =
      (qs.map (fun q => stackLaw hd rate q.event)).prod * stackLaw hd rate B := by
  induction qs with
  | nil => simp [joined, tail_zero]
  | cons q qs ih =>
    rw [joined_cons, measure_withTail hd rate (unique _ _) q.adapted (measurable_joined hb qs),
      ih, List.map_cons, List.prod_cons, mul_assoc]
    rfl

/-- Arrivals and observed stable states on a prescribed path. -/
structure Addition (d : ℕ) where
  domain : Set (Site d)
  arrivals : Site d → ℕ
  observed : Site d → Cell
  mark : State d → Stacks d → Prop
  adapted : Adapted mark

def Addition.round (a : Addition d) (c : Site d → Cell) : Round d where
  domain := a.domain
  cells x := (c x).receiveN (a.arrivals x)
  mark s τ := s.cells = a.observed ∧ a.mark s τ
  adapted := fun s τ h τ' he => ⟨h.1,a.adapted s τ h.2 τ' he⟩

def rounds (c : Site d → Cell) : List (Addition d) → List (Round d)
  | [] => []
  | a :: as => a.round c :: rounds a.observed as

theorem additions (hd : 0 < d) (rate : ℝ≥0) {B : Set (Stacks d)}
    (hb : MeasurableSet B) (η : InitialConfig d) (as : List (Addition d)) :
    let qs := rounds (fun x => .active (η x)) as
    stackLaw hd rate {τ | joined τ B 0 qs} =
      (qs.map (fun q => stackLaw hd rate q.event)).prod * stackLaw hd rate B :=
  measure_joined hd rate hb _

end PC005215.Fresh
end

-- FreshFinite
section
open MeasureTheory
open scoped NNReal
namespace PC005215.Fresh

open PC005215.Finite.Wired
variable {d : ℕ} {τ : Stacks d}

/-- A fair tape suffices simultaneously for every finite domain and every
assignment of cells, including sleepers and arbitrary exterior cells. -/
theorem finish_of_fair (hf : Fair τ) (hd : 0 < d) (V : Finset (Site d))
    (c : Site d → Cell) :
    ∃ l u, run V τ l ⟨c, fun _ => 0⟩ = some u ∧ ∀ x ∈ V, ¬ (u.cells x).ready := by
  have aux (S : Finset (Site d)) (c : Site d → Cell)
      (hc : ∀ x ∈ V, x ∉ S → c x ≠ .sleeping) :
      ∃ l u, run V τ l ⟨c, fun _ => 0⟩ = some u ∧ ∀ x ∈ V, ¬ (u.cells x).ready := by
    induction S using Finset.induction_on generalizing c with
    | empty =>
      let η : InitialConfig d := fun x => match c x with
        | .active k => k
        | .sleeping => 0
      have hs : Valid V τ (fun x => .active (η x)) ⟨c, fun _ => 0⟩ := by
        intro x hx
        have hne := hc x hx (Finset.notMem_empty _)
        cases he : c x with
        | sleeping => exact (hne he).elim
        | active k => simp [η,he,incoming,jumpCount,localRun]
      obtain ⟨xs,t,hr,ht⟩ := hf.exists_stabilizing hd V η
      apply finish (v := t.used)
      intro l u hl
      exact (valid_start.multi hr).least ht hs (fun _ => Nat.zero_le _) hl
    | @insert i S _ ih =>
      have hc' (x) (hx : x ∈ V) (h : x ∉ S) : push i c x ≠ .sleeping := by
        by_cases e : x = i
        · subst x
          rw [push_here]
          cases c i <;> simp [Cell.receive]
        · rw [push_else e]
          exact hc x hx (by simp [h,e])
      obtain ⟨xs,t,hr,ht⟩ := ih (push i c) hc'
      exact finish_before_push hr ht
  exact aux V c (fun _ hx h => (h hx).elim)

theorem history_one (hd : 0 < d) (rate : ℝ≥0) (V : Finset (Site d)) (c : Site d → Cell) :
    stackLaw hd rate (history V c (fun _ _ => True)) = 1 := by
  rw [← prob_compl_eq_zero_iff (measurable_history (Fresh.unique V c)
    (fun _ _ _ _ _ => trivial)), ← mem_ae_iff]
  filter_upwards [ae_fair hd rate] with τ hf
  obtain ⟨xs,s,hr,hs⟩ := finish_of_fair hf hd V c
  exact ⟨xs,s,hr,hs,trivial⟩

theorem tail_law (hd : 0 < d) (rate : ℝ≥0) (V : Finset (Site d)) (c : Site d → Cell)
    {B : Set (Stacks d)} (hb : MeasurableSet B) :
    stackLaw hd rate (withTail V c (fun _ _ => True) B) = stackLaw hd rate B := by
  rw [measure_withTail hd rate (Fresh.unique V c) (fun _ _ _ _ _ => trivial) hb,
    history_one, one_mul]

/-- The full directed jump counts are observations of the consumed prefixes.
A predicate can select exactly those edges that leave a chosen domain. -/
theorem adapted_jumps (p : State d → (Site d → Direction d → ℕ) → Prop) :
    Adapted (fun s τ => p s (fun x e => jumpCount τ x e (s.used x))) := by
  intro s τ hp τ' he
  have h : (fun x e => jumpCount τ' x e (s.used x)) =
      (fun x e => jumpCount τ x e (s.used x)) := by
    funext x e
    apply Finset.sum_congr rfl
    intro k hk
    rw [he x k (Finset.mem_range.mp hk)]
  rw [h]
  exact hp

/-- For a killed domain, incoming counts at exterior sites are the exit marks.
The expression retains the full terminal state and the odometer. -/
theorem adapted_arrivals (p : State d → (Site d → ℕ) → Prop) :
    Adapted (fun s τ => p s (incoming τ s.used)) :=
  adapted_jumps (fun s j => p s (fun y => ∑ e : Direction d, j (source y e) e))

theorem measure_taboo (hd : 0 < d) (rate : ℝ≥0) (D F : Set (Site d)) (c : Site d → Cell)
    (p : State d → (Site d → ℕ) → Prop)
    {B : Set (Stacks d)} (hb : MeasurableSet B) :
    let P := fun s τ => p s (incoming τ s.used)
    stackLaw hd rate (withTail (D \ F) c P B) =
      stackLaw hd rate (history (D \ F) c P) * stackLaw hd rate B :=
  measure_withTail hd rate (Fresh.unique _ _) (adapted_arrivals p) hb

end PC005215.Fresh
end

-- WiredDist
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} {V : Finset (Site d)}

def bed (S : Finset ↥V) (x : Site d) : Cell :=
  if h : x ∈ V then (if (⟨x,h⟩ : ↥V) ∈ S then .sleeping else .active 0) else .active 0

def stops (T U : Finset ↥V) (s : State d) (_ : Stacks d) : Prop :=
  s.cells = bed U ∧ (∀ i ∈ T, s.used i.val = 0) ∧ Disjoint U T

def event (T : Finset ↥V) (c : Site d → Cell) (U : Finset ↥V) : Set (Stacks d) :=
  Fresh.history V c (stops T U)

def dist (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (c : Site d → Cell) : Vec ↥V :=
  fun U => (stackLaw hd r).real (event T c U)

def X (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (i : ↥V) : Op ↥V :=
  ∑ S, (LinearMap.proj S : Vec ↥V →ₗ[ℝ] ℝ).smulRight (dist hd r T (push i.val (bed S)))

variable (hd : 0 < d) (r : ℝ≥0) (T U : Finset ↥V) (c : Site d → Cell)

theorem stops_adapted : Fresh.Adapted (stops T U) := fun _ _ h _ _ => h

theorem event_measurable : MeasurableSet (event T c U) :=
  Fresh.measurable_history (Fresh.unique V c) (stops_adapted T U)

@[simp] theorem X_point (i : ↥V) (S : Finset ↥V) :
    X hd r T i (point S) = dist hd r T (push i.val (bed S)) := by
  simp [X, LinearMap.sum_apply, point_apply, ite_smul]

end

end PC005215.Finite.Wired
end

-- WiredMass
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Finite.Wired

variable {d : ℕ} {V : Finset (Site d)}

theorem event_disjoint (T : Finset ↥V) (c : Site d → Cell) :
    Pairwise (fun U U' => Disjoint (event T c U) (event T c U')) := by
  intro U U' h
  apply Set.disjoint_left.mpr
  rintro τ ⟨xs,s,hs,hstable,hbed,_⟩ ⟨ys,t,ht,hstable',hbed',_⟩
  have hu := unique hs ht hstable hstable'
  apply h
  ext i
  have hi := same_cells hs ht hu i.val i.property
  rw [hbed,hbed'] at hi
  by_cases e : i ∈ U <;> by_cases e' : i ∈ U' <;>
    simp [bed, i.property, e, e'] at hi ⊢

theorem dist_mass_le (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (c : Site d → Cell) :
    ∑ S, dist hd r T c S ≤ 1 := by
  unfold dist
  rw [← measureReal_iUnion_fintype (f := event T c) (event_disjoint T c)
    (fun S => event_measurable T S c)]
  exact measureReal_le_one

theorem X_mass_le (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (i : ↥V)
    (p : Vec ↥V) (hp : 0 ≤ p) :
    ∑ S, X hd r T i p S ≤ ∑ S, p S := by
  conv_lhs => rw [← point_expand p]
  simp only [map_sum, map_smul, X_point, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (hp S) (dist_mass_le hd r T _)

end PC005215.Finite.Wired
end

-- WiredCompose
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} {V : Finset (Site d)} {T S U : Finset ↥V}
    {τ : Stacks d} {s t : State d} {xs : List (Site d)} {c : Site d → Cell}

theorem bed_in (S : Finset ↥V) (i : ↥V) :
    bed S i.val = if i ∈ S then .sleeping else .active 0 := by
  simp [bed, i.property]

theorem bed_eq {S U : Finset ↥V} (h : bed S = bed U) : S = U := by
  ext i
  have he := congrFun h i.val
  rw [bed_in,bed_in] at he
  by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;> simp_all

theorem bed_quiet (S : Finset ↥V) (x : Site d) (hx : x ∈ V) : ¬ (bed S x).ready := by
  simp only [bed,hx,↓reduceDIte]
  split <;> simp [Cell.ready]

theorem stable_is_bed (hs : ∀ x ∈ V, ¬ (s.cells x).ready)
    (hout : ∀ x ∉ V, s.cells x = .active 0) :
    ∃ S : Finset ↥V, s.cells = bed S := by
  refine ⟨Finset.univ.filter (fun i : ↥V => s.cells i.val = .sleeping), ?_⟩
  funext x
  by_cases hx : x ∈ V
  · have h := hs x hx
    cases he : s.cells x with
    | sleeping => simp [bed,hx,he]
    | active n =>
      cases n with
      | zero => simp [bed,hx,he]
      | succ n => rw [he] at h; exact (h trivial).elim
  · simp [bed,hx,hout x hx]

theorem blank_start (h : run V τ xs ⟨c,fun _ => 0⟩ = some s)
    (hstop : stops T U s τ) (i : ↥V) (hi : i ∈ T) : c i.val = .active 0 := by
  have hloc := valid_start.multi h i.val i.property
  have hni : i ∉ U := fun h => Finset.disjoint_left.mp hstop.2.2 h hi
  rw [hstop.2.1 i hi,localRun,hstop.1,bed_in,ite_eq_right hni,Option.some.injEq] at hloc
  cases n : incoming τ s.used i.val with
  | zero => rw [n] at hloc; exact hloc
  | succ m =>
    rw [n,Cell.receiveN_succ] at hloc
    cases he : (c i.val).receiveN m <;> simp [he, Cell.receive] at hloc

theorem event_avoids (h : τ ∈ event T c U) (i : ↥V) (hi : i ∈ T) :
    c i.val = .active 0 := by
  obtain ⟨_,_,hr,_,hp⟩ := h
  exact blank_start hr hp i hi

theorem tail_after (V : Finset (Site d)) (τ : Stacks d) (l : List (Site d))
    (s : State d) :
    run V τ l s = (run V (Fresh.tail s.used τ) l ⟨s.cells,fun _ => 0⟩).map
      (fun u => ⟨u.cells,s.used + u.used⟩) := by
  have h := tail_run V τ l s.used ⟨s.cells,fun _ => 0⟩
  change run V τ l ⟨s.cells,s.used + 0⟩ = _ at h
  rw [add_zero] at h
  exact h

def stage (T : Finset ↥V) (i : ↥V) (c : Site d → Cell) (U S : Finset ↥V) :=
  Fresh.withTail V c (stops T S) (event T (push i.val (bed S)) U)

theorem event_push_union (T : Finset ↥V) (i : ↥V) (c : Site d → Cell) (U : Finset ↥V) :
    event T (push i.val c) U = ⋃ S, stage T i c U S := by
  ext τ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨ys,t,ht,hst,hm⟩
    obtain ⟨xs,s,hs,hss⟩ := finish_before_push ht hst
    obtain ⟨l,hl⟩ := continue_run ht hst (run_push hs i.val)
    have hout (x) (hx : x ∉ V) : s.cells x = .active 0 := by
      have h := outside hl hx
      have hi : x ≠ i.val := fun e => hx (e ▸ i.property)
      rw [hm.1] at h
      simpa [bed,hx,push_else hi] using h.symm
    obtain ⟨S,hS⟩ := stable_is_bed hss hout
    rw [tail_after] at hl
    obtain ⟨u,hu,het⟩ := Option.map_eq_some_iff.mp hl
    subst t
    have hs0 (j : ↥V) (hj : j ∈ T) : s.used j.val = 0 ∧ u.used j.val = 0 :=
      Nat.add_eq_zero_iff.mp (hm.2.1 j hj)
    have hu' : stops T U u (Fresh.tail s.used τ) :=
      ⟨hm.1,fun j hj => (hs0 j hj).2,hm.2.2⟩
    have hd : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have hb := blank_start hu hu' j hj'
      change push i.val s.cells j.val = _ at hb
      by_cases he : j.val = i.val
      · rw [he,push_here] at hb
        cases hcell : s.cells i.val <;> simp [hcell, Cell.receive] at hb
      · rw [push_else he,hS,bed_in,ite_eq_left hj] at hb
        contradiction
    refine ⟨S,xs,s,hs,hss,⟨hS,fun j hj => (hs0 j hj).1,hd⟩,l,u,?_,hst,hu'⟩
    rw [← hS]
    exact hu
  · rintro ⟨S,xs,s,hs,_,hm,l,u,hu,hst,hstop⟩
    rw [← hm.1] at hu
    refine ⟨xs ++ l, ⟨u.cells,s.used + u.used⟩, ?_, hst,
      hstop.1,fun j hj => ?_,hstop.2.2⟩
    · rw [run_append,run_push hs i.val,Option.bind_some,tail_after]
      exact congrArg (Option.map (fun t : State d => State.mk t.cells (s.used+t.used))) hu
    · change s.used j.val + u.used j.val = 0
      rw [hm.2.1 j hj,hstop.2.1 j hj]

theorem event_bed (T S U : Finset ↥V) (h : Disjoint S T) :
    event T (bed S) U = if U = S then Set.univ else ∅ := by
  ext τ
  by_cases he : U = S
  · subst U
    rw [ite_eq_left rfl]
    exact iff_true_intro ⟨[],⟨bed S,fun _ => 0⟩,rfl,bed_quiet S,rfl,fun _ _ => rfl,h⟩
  rw [ite_eq_right he]
  refine iff_false_intro ?_
  rintro ⟨xs,t,ht,hst,hm⟩
  have hs : run V τ [] ⟨bed S,fun _ => 0⟩ = some ⟨bed S,fun _ => 0⟩ := rfl
  have hused := unique ht hs hst (bed_quiet S)
  apply he
  apply bed_eq
  funext y
  by_cases hy : y ∈ V
  · rw [← hm.1]; exact same_cells ht hs hused _ hy
  · simp [bed,hy]

theorem dist_bed (hd : 0 < d) (r : ℝ≥0) (T S : Finset ↥V) (h : Disjoint S T) :
    dist hd r T (bed S) = point S := by
  funext U
  rw [point_apply,dist,event_bed _ _ _ h]
  split <;> simp

theorem X_dist (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (i : ↥V) (c : Site d → Cell) :
    X hd r T i (dist hd r T c) = dist hd r T (push i.val c) := by
  funext U
  have hp : Pairwise (fun S R => Disjoint (stage T i c U S) (stage T i c U R)) := by
    intro S R h
    apply Set.disjoint_left.mpr
    rintro τ ⟨xs,s,hs,hst,hp,_⟩ ⟨ys,t,ht,htt,hq,_⟩
    exact Set.disjoint_left.mp (event_disjoint T c h)
      (show τ ∈ event T c S from ⟨xs,s,hs,hst,hp⟩) ⟨ys,t,ht,htt,hq⟩
  have hm (S) : MeasurableSet (stage T i c U S) :=
    Fresh.measurable_withTail (Fresh.unique V c) (stops_adapted T S)
      (event_measurable T U _)
  conv_lhs => rw [← point_expand (dist hd r T c)]
  simp only [map_sum, map_smul, X_point, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change _ = (stackLaw hd r).real (event T (push i.val c) U)
  rw [event_push_union, measureReal_iUnion_fintype hp hm]
  apply Finset.sum_congr rfl
  intro S _
  unfold stage
  simp only [Measure.real, Fresh.measure_withTail hd r (Fresh.unique V c)
    (stops_adapted T S) (event_measurable T U (push i.val (bed S))), ENNReal.toReal_mul]
  rfl

end

end PC005215.Finite.Wired
end

-- HarmonicDist
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic

open PC005215.Finite PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} {V : Finset (Site d)}
  {η : InitialConfig d} {τ : Stacks d} {S : Finset ↥V} {c : Site d → Cell}

theorem bed_mass (S : Finset ↥V) : ∑ w ∈ V, (bed S w).mass = S.card := by
  rw [← Finset.sum_finset_coe]
  have h (i : ↥V) : (bed S i.val).mass = if i ∈ S then 1 else 0 := by
    rw [bed_in]
    split <;> rfl
  simp only [h]
  change (∑ i : ↥V, if i ∈ S then 1 else 0) = S.card
  simp [Finset.inter_eq_right.mpr (show S ⊆ V.attach from fun _ _ => Finset.mem_attach _ _)]

/-- Number of final particles, set to zero when the tape has no stopping history. -/
def retained (V : Finset (Site d)) (c : Site d → Cell) (τ : Stacks d) : ℝ :=
  ∑ S : Finset ↥V, (event ∅ c S).indicator (fun _ => (S.card : ℝ)) τ

theorem retained_eq (h : τ ∈ event ∅ c S) : retained V c τ = S.card := by
  unfold retained
  rw [Finset.sum_eq_single S]
  · exact Set.indicator_of_mem h _
  · intro R _ hR
    exact Set.indicator_of_notMem (fun hr => Set.disjoint_left.mp (event_disjoint ∅ c hR) hr h) _
  · simp

theorem retained_zero (h : ¬ ∃ S : Finset ↥V, τ ∈ event ∅ c S) : retained V c τ = 0 := by
  exact Finset.sum_eq_zero fun S _ => Set.indicator_of_notMem (fun hh => h ⟨S,hh⟩) _

theorem retained_nonneg (V : Finset (Site d)) (c : Site d → Cell) (τ : Stacks d) :
    0 ≤ retained V c τ := by
  by_cases h : ∃ S : Finset ↥V, τ ∈ event ∅ c S
  · obtain ⟨S,hS⟩ := h
    rw [retained_eq hS]
    positivity
  · rw [retained_zero h]

theorem retained_le (V : Finset (Site d)) (η : InitialConfig d) (τ : Stacks d) :
    retained V (initialState η).cells τ ≤ ∑ w ∈ V, (η w : ℝ) := by
  by_cases h : ∃ S : Finset ↥V, τ ∈ event ∅ (initialState η).cells S
  · obtain ⟨S,hS⟩ := h
    rw [retained_eq hS]
    obtain ⟨xs,s,hs,_,hm⟩ := hS
    have hm' := run_mass_balance (V := V) (η := η) hs
    rw [hm.1, bed_mass] at hm'
    exact_mod_cast (show S.card ≤ ∑ w ∈ V, η w by omega)
  · rw [retained_zero h]
    positivity

theorem retained_push_le (η : InitialConfig d) (i : ↥V) (τ : Stacks d) :
    retained V (push i.val (initialState η).cells) τ ≤
      retained V (initialState η).cells τ + 1 := by
  let c := (initialState η).cells
  by_cases h : ∃ S : Finset ↥V, τ ∈ event ∅ (push i.val c) S
  · obtain ⟨S,hS⟩ := h
    rw [retained_eq hS]
    have hR := hS
    rw [event_push_union, Set.mem_iUnion] at hR
    obtain ⟨R,xs,s,hs,hst,hm,_⟩ := hR
    rw [retained_eq (show τ ∈ event ∅ c R from ⟨xs,s,hs,hst,hm⟩)]
    obtain ⟨ys,t,ht,hst,htm⟩ := hS
    have he : push i.val c = (initialState (Function.update η i.val (η i.val+1))).cells := by
      funext x
      by_cases hx : x = i.val <;> simp [c, push, initialState, Cell.receive, hx]
    rw [he] at ht
    have hu := total_mass_single_le (η := η) i.property hs ht hst
    rw [htm.1, hm.1, bed_mass, bed_mass] at hu
    exact_mod_cast hu
  · rw [retained_zero h]
    exact add_nonneg (retained_nonneg _ _ _) zero_le_one

variable (hd : 0 < d) (r : ℝ≥0)

theorem retained_integrable (V : Finset (Site d)) (c : Site d → Cell) :
    Integrable (retained V c) (stackLaw hd r) :=
  integrable_finsetSum _ fun S _ =>
    (integrable_const (S.card : ℝ)).indicator (event_measurable ∅ S c)

theorem occupancy_sum (V : Finset (Site d)) (c : Site d → Cell) :
    (∑ i : ↥V, occupancy i (Wired.dist hd r ∅ c)) =
      ∫ τ, retained V c τ ∂stackLaw hd r := by
  simp only [occupancy_def, retained]
  rw [Finset.sum_comm, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_mul, integral_indicator (event_measurable _ _ _), setIntegral_const,
      smul_eq_mul, mul_comm]
    simp [Wired.dist, Finset.inter_eq_right.mpr (show S ⊆ V.attach from fun _ _ => Finset.mem_attach _ _)]
  · intro S _
    exact (integrable_const (S.card : ℝ)).indicator (event_measurable ∅ S c)

theorem occupancy_sum_le (V : Finset (Site d)) (η : InitialConfig d) :
    (∑ i : ↥V, occupancy i (Wired.dist hd r ∅ (initialState η).cells)) ≤
      ∑ w ∈ V, (η w : ℝ) := by
  rw [occupancy_sum]
  have h := integral_mono (retained_integrable hd r V (initialState η).cells)
    (integrable_const _) (retained_le V η)
  simpa using h

theorem occupancy_push_le (η : InitialConfig d) (i : ↥V) :
    (∑ j, occupancy j (Wired.dist hd r (∅ : Finset ↥V) (push i.val (initialState η).cells))) ≤
    (∑ j, occupancy j (Wired.dist hd r (∅ : Finset ↥V) (initialState η).cells)) + 1 := by
  rw [occupancy_sum, occupancy_sum]
  have h := integral_mono (retained_integrable hd r V (push i.val (initialState η).cells))
    ((retained_integrable hd r V (initialState η).cells).add (integrable_const 1))
    (retained_push_le η i)
  simp only [Pi.add_apply] at h
  rw [integral_add (retained_integrable hd r _ _) (integrable_const 1)] at h
  simpa using h

end
end PC005215.Harmonic
end

-- WiredList
section
open scoped NNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} {V : Finset (Site d)} {hd : 0 < d} {r : ℝ≥0}

def listCells (l : List ↥V) (x : Site d) : Cell :=
  if h : x ∈ V then .active (l.count ⟨x,h⟩) else .active 0

def restrictInput (V : Finset (Site d)) (η : InitialConfig d) : InitialConfig d :=
  fun x => if x ∈ V then η x else 0

def activeOn (V : Finset (Site d)) (η : InitialConfig d) : Site d → Cell :=
  (initialState (restrictInput V η)).cells

theorem listCells_nil : listCells ([] : List ↥V) = bed (∅ : Finset ↥V) := by
  ext x
  simp [listCells, bed]

theorem listCells_cons (i : ↥V) (l : List ↥V) :
    listCells (i :: l) = push i.val (listCells l) := by
  ext x
  by_cases h : x = i.val
  · subst x
    rw [push_here]
    simp [listCells, i.property, Cell.receive]
  rw [push_else h]
  by_cases hx : x ∈ V
  · have hi : i ≠ (⟨x,hx⟩ : ↥V) := fun he => h (congrArg Subtype.val he.symm)
    simp [listCells, hx, hi]
  simp [listCells, hx]

theorem listCells_active {l : List ↥V} {η : InitialConfig d}
    (h : ∀ i : ↥V, l.count i = η i.val) : listCells l = activeOn V η := by
  ext x
  by_cases hx : x ∈ V <;>
    simp [listCells, activeOn, restrictInput, initialState, hx, h]

theorem exists_particles (V : Finset (Site d)) (η : InitialConfig d) :
    ∃ l : List ↥V, ∀ i : ↥V, l.count i = η i.val := by
  have h (S : Finset ↥V) :
      ∃ l : List ↥V, ∀ i : ↥V, l.count i = if i ∈ S then η i.val else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert i S hi ih =>
      obtain ⟨l,hl⟩ := ih
      refine ⟨List.replicate (η i.val) i ++ l, ?_⟩
      intro j
      by_cases e : j = i
      · subst j
        simp [hl, hi]
      · simp [List.count_replicate, hl, e, Ne.symm e]
  simpa using h Finset.univ

def particles (V : Finset (Site d)) (η : InitialConfig d) : List ↥V :=
  Classical.choose (exists_particles V η)

@[simp] theorem particles_count (V : Finset (Site d)) (η : InitialConfig d) (i : ↥V) :
    (particles V η).count i = η i.val :=
  Classical.choose_spec (exists_particles V η) i

theorem particles_count_dec (V : Finset (Site d)) (η : InitialConfig d) (i : ↥V) :
    @List.count ↥V instBEqOfDecidableEq i (particles V η) = η i.val := by
  have e : (@instBEqOfDecidableEq ↥V _) = (inferInstance : BEq ↥V) := by
    have H : ∀ a b : ↥V, (@BEq.beq ↥V instBEqOfDecidableEq a b) = (a == b) := by
      intro a b
      change decide (a = b) = (a == b)
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm)
    exact congrArg BEq.mk (funext fun a => funext (H a))
  rw [e, particles_count]

@[simp] theorem particles_cells (V : Finset (Site d)) (η : InitialConfig d) :
    listCells (particles V η) = activeOn V η :=
  listCells_active (particles_count V η)

theorem particles_cells_cons (V : Finset (Site d)) (η : InitialConfig d) (i : ↥V) :
    listCells (i :: particles V η) = activeOn V (Function.update η i.val (η i.val + 1)) := by
  apply listCells_active
  intro j
  by_cases he : j = i
  · subst j
    simp
  · have hne : j.val ≠ i.val := fun h => he (Subtype.ext h)
    simp [Function.update_of_ne hne, Ne.symm he]

/-- Composition and the empty-input law are sufficient to identify the law of
any finite active list, including all the joint no-visit restrictions. -/
structure Linked {K : Chain ↥V} (A : Operators K) (hd : 0 < d) (r : ℝ≥0) : Prop where
  steps : A.X = X hd r
  compose : ∀ (T : Finset ↥V) (i : ↥V) (c : Site d → Cell),
    X hd r T i (dist hd r T c) = dist hd r T (push i.val c)
  empty : ∀ (T : Finset ↥V), dist hd r T (bed (∅ : Finset ↥V)) = point ∅

variable {K : Chain ↥V} {A : Operators K}

theorem linked_X (h : A.X = X hd r) : Linked A hd r :=
  ⟨h, fun T i c => X_dist hd r T i c, fun T => dist_bed hd r T ∅ (by simp)⟩

theorem Linked.applyList_eq (h : Linked A hd r) (T : Finset ↥V) (l : List ↥V) :
    A.applyList T l (point ∅) = dist hd r T (listCells l) := by
  induction l with
  | nil => rw [listCells_nil, h.empty]; rfl
  | cons i l ih =>
    change A.X T i (A.applyList T l (point ∅)) = _
    rw [h.steps, ih, h.compose, listCells_cons]

theorem Linked.applyList_active (h : Linked A hd r) (T : Finset ↥V) (η : InitialConfig d) :
    A.applyList T (particles V η) (point ∅) = dist hd r T (activeOn V η) := by
  rw [h.applyList_eq, particles_cells]

theorem Linked.applyList_add (h : Linked A hd r) (T : Finset ↥V) (η : InitialConfig d) (i : ↥V) :
    A.applyList T (i :: particles V η) (point ∅) =
      dist hd r T (activeOn V (Function.update η i.val (η i.val + 1))) := by
  rw [h.applyList_eq, particles_cells_cons]

theorem Linked.active_mono (h : Linked A hd r) {η ξ : InitialConfig d}
    (hle : ∀ i ∈ V, η i ≤ ξ i) (w : ↥V) :
    occupancy w (dist hd r ∅ (activeOn V η)) ≤ occupancy w (dist hd r ∅ (activeOn V ξ)) := by
  rw [← h.applyList_active, ← h.applyList_active]
  apply A.monotone_active
  intro i
  rw [particles_count_dec, particles_count_dec]
  exact hle i.val i.property

theorem Linked.active_own (h : Linked A hd r) (η : InitialConfig d) (i : ↥V) :
    K.sleep * total (dist hd r {i} (activeOn V η)) ≤
      occupancy i (dist hd r ∅ (activeOn V (Function.update η i.val (η i.val + 1)))) -
      occupancy i (dist hd r ∅ (activeOn V η)) := by
  rw [← h.applyList_active, ← h.applyList_add, ← h.applyList_active]
  exact A.add_own _ _

end

end PC005215.Finite.Wired
end

-- WiredHead
section
open MeasureTheory
open scoped NNReal ENNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} (hd : 0 < d) (s : ℝ≥0) (x : Site d)

def headStop : Fresh.Stop (Site d) (Instruction d) (Instruction d) where
  cut _ := Function.update (fun _ : Site d => (0 : ℕ)) x 1
  event b := {τ | τ (x,0) = b}
  finite := by
    intro _
    apply (Set.finite_singleton (x, (0 : ℕ))).subset
    rintro ⟨y,k⟩ hk
    change k < Function.update (fun _ : Site d => (0 : ℕ)) x 1 y at hk
    by_cases e : y = x
    · subst y
      simp at hk
      simp [hk]
    · simp [Function.update_of_ne e] at hk
  reads := by
    intro b τ hb τ' he
    exact (he x 0 (by simp)).trans hb
  disjoint := by
    intro a b hab
    exact Set.disjoint_left.mpr (fun τ ha hb => hab (Eq.trans (Eq.symm ha) hb))

theorem headStop_post (B : Instruction d → Set (Stacks d)) :
    (headStop x).post B =
      {τ : Stacks d | Fresh.tail (Function.update (fun _ : Site d => 0) x 1) τ ∈ B (τ (x,0))} := by
  ext τ
  simp only [Fresh.Stop.post, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    headStop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b,rfl,hb⟩
    exact hb
  · exact fun h => ⟨_,rfl,h⟩

theorem headStop_event (b : Instruction d) :
    stackLaw hd s ((headStop x).event b) = instructionPMF hd s b := by
  have hh : (headStop x).event b =
      (({(x,0)} : Finset (Site d × ℕ)) : Set (Site d × ℕ)).pi
        (fun _ => ({b} : Set (Instruction d))) := by
    ext τ
    simp [headStop]
  rw [hh, stackLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    Finset.prod_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem measurable_head (B : Instruction d → Set (Stacks d)) (hB : ∀ b, MeasurableSet (B b)) :
    MeasurableSet
      {τ : Stacks d | Fresh.tail (Function.update (fun _ : Site d => 0) x 1) τ ∈ B (τ (x,0))} := by
  rw [← headStop_post]
  exact (headStop x).measurable_post hB

theorem measure_head (B : Instruction d → Set (Stacks d)) (hB : ∀ b, MeasurableSet (B b)) :
    stackLaw hd s
      {τ : Stacks d | Fresh.tail (Function.update (fun _ : Site d => 0) x 1) τ ∈ B (τ (x,0))} =
      ∑ b, instructionPMF hd s b * stackLaw hd s (B b) := by
  rw [← headStop_post]
  have h := (headStop x).measure_post (instructionPMF hd s).toMeasure hB
  rw [tsum_fintype] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro b _
  change stackLaw hd s ((headStop x).event b) * stackLaw hd s (B b) = _
  rw [headStop_event]

theorem real_head (B : Instruction d → Set (Stacks d)) (hB : ∀ b, MeasurableSet (B b)) :
    (stackLaw hd s).real
      {τ : Stacks d | Fresh.tail (Function.update (fun _ : Site d => 0) x 1) τ ∈ B (τ (x,0))} =
      ∑ b, (instructionPMF hd s b).toReal * (stackLaw hd s).real (B b) := by
  simp only [Measure.real, measure_head hd s x B hB]
  rw [ENNReal.toReal_sum (fun b _ => ENNReal.mul_ne_top
      ((instructionPMF hd s).apply_ne_top b) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

end

end PC005215.Finite.Wired
end

-- WiredFirst
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} {V : Finset (Site d)} (i : ↥V) (c : Site d → Cell) (n : ℕ)

def firstCells : Instruction d → (Site d → Cell)
  | none => if n = 0 then Function.update c i.val .sleeping else push i.val c
  | some u => if step V i u ∈ V then push (step V i u) c else c

def firstCount (x : Site d) : Site d → ℕ := Function.update (fun _ => 0) x 1

theorem topple_first (hc : c i.val = .active n) (τ : Stacks d) :
    topple V τ ⟨push i.val c, fun _ => 0⟩ i.val =
      some ⟨firstCells i c n (τ (i.val, 0)), firstCount i.val⟩ := by
  have hi : i.val ∈ (V : Set (Site d)) := i.property
  unfold topple
  cases τ (i.val, 0) with
  | none =>
    by_cases hn : n = 0 <;> simp [hi, hc, Cell.receive, firstCells, firstCount, hn, push]
  | some u =>
    obtain ⟨a,b⟩ := u
    have hreset : Function.update (push i.val c) i.val (.active n) = c := by
      rw [push, Function.update_idem, ← hc, Function.update_eq_self]
    simp only [hi, ↓reduceIte, push_here, hc, Cell.receive, hreset, firstCells, step,
      firstCount, Finset.mem_coe]
    rfl

variable (T U : Finset ↥V)

/-- No consumption is allowed at taboo sites. The initial step occurs off the taboo set. -/
theorem event_first (hi : i ∉ T) (hc : c i.val = .active n) :
    event T (push i.val c) U =
      {τ : Stacks d | Fresh.tail (firstCount i.val) τ ∈
        event T (firstCells i c n (τ (i.val,0))) U} := by
  ext τ
  let v := firstCount i.val
  let b := firstCells i c n (τ (i.val,0))
  have hv : ∀ j ∈ T, v j.val = 0 := by
    intro j hj
    have hne : j.val ≠ i.val := fun h => hi ((Subtype.ext h : j = i) ▸ hj)
    exact Function.update_of_ne hne _ _
  have h0 : run V τ [i.val] ⟨push i.val c, fun _ => 0⟩ = some ⟨b,v⟩ := by
    rw [run, topple_first i c n hc]
    rfl
  have hshift (xs : List (Site d)) :
      run V τ xs ⟨b,v⟩ =
        (run V (Fresh.tail v τ) xs ⟨b,0⟩).map (fun s => ⟨s.cells, v + s.used⟩) := by
    simpa using tail_run V τ xs v ⟨b,0⟩
  change τ ∈ Fresh.history V (push i.val c) (stops T U) ↔
    Fresh.tail v τ ∈ Fresh.history V b (stops T U)
  constructor
  · rintro ⟨ys,t,ht,hstable,he,hz,hdis⟩
    obtain ⟨xs,hxs⟩ := continue_run ht hstable h0
    rw [hshift, Option.map_eq_some_iff] at hxs
    obtain ⟨s,hs,rfl⟩ := hxs
    refine ⟨xs,s,hs,hstable,he,?_,hdis⟩
    intro j hj
    have hj' : v j.val + s.used j.val = 0 := hz j hj
    simpa [hv j hj] using hj'
  · rintro ⟨xs,s,hs,hstable,he,hz,hdis⟩
    refine ⟨[i.val] ++ xs,⟨s.cells,v + s.used⟩,?_,hstable,he,?_,hdis⟩
    · rw [run_append, h0]
      change run V (Fresh.tail v τ) xs ⟨b,0⟩ = some s at hs
      exact (hshift xs).trans (by rw [hs]; rfl)
    · intro j hj
      exact (congrArg₂ (· + ·) (hv j hj) (hz j hj)).trans rfl

variable (hd : 0 < d) (r : ℝ≥0)

theorem dist_first_sum (hi : i ∉ T) (hc : c i.val = .active n) :
    dist hd r T (push i.val c) =
      ∑ b : Instruction d, (instructionPMF hd r b).toReal • dist hd r T (firstCells i c n b) := by
  funext S
  simp only [dist, event_first i c n T S hi hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact real_head hd r i.val (fun b => event T (firstCells i c n b) S)
    (fun _ => event_measurable _ _ _)

theorem dist_first (hr : 0 < r)
    (hx : ∀ (j : ↥V) (g : Site d → Cell), X hd r T j (dist hd r T g) =
      dist hd r T (push j.val g))
    (hi : i ∉ T) (hc : c i.val = .active n) :
    dist hd r T (push i.val c) =
      (chain hd V r hr).sleep •
        dist hd r T (if n = 0 then Function.update c i.val .sleeping else push i.val c) +
      (1 - (chain hd V r hr).sleep) •
        weighted (chain hd V r hr).P (chain hd V r hr).exit (X hd r T) i (dist hd r T c) := by
  rw [dist_first_sum i c n T hd r hi hc, ← instruction_split]
  apply Finset.sum_congr rfl
  intro u _
  cases u with
  | none => rfl
  | some e =>
    by_cases h : step V i e ∈ V
    · simp [firstCells, jump, h, hx]
    · simp [firstCells, jump, h]

end

end PC005215.Finite.Wired
end

-- WiredOps
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} {V : Finset (Site d)} (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)

theorem op_points {A B : Op ↥V} (h : ∀ S, A (point S) = B (point S)) : A = B := by
  apply LinearMap.ext
  intro p
  rw [← point_expand p]
  simp only [map_sum, map_smul, h]

theorem X_nonneg (T : Finset ↥V) (i : ↥V) (p : Vec ↥V) (hp : 0 ≤ p) :
    0 ≤ X hd r T i p := by
  rw [← point_expand p]
  simp only [map_sum, map_smul, X_point]
  exact Finset.sum_nonneg fun S _ => smul_nonneg (hp S) (show 0 ≤ dist hd r T _ from
    fun _ => measureReal_nonneg)

theorem X_zero (T : Finset ↥V) (i : ↥V) (hi : i ∈ T) : X hd r T i = 0 := by
  apply op_points
  intro S
  rw [X_point]
  funext U
  have h : event T (push i.val (bed S)) U = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro τ hτ
    have he := event_avoids hτ i hi
    rw [push_here, bed_in] at he
    split at he <;> cases he
  simp [dist,h]

theorem X_restrict (T : Finset ↥V) (i j : ↥V) (p : Vec ↥V) (hp : 0 ≤ p) :
    X hd r (insert j T) i p ≤ X hd r T i p := by
  rw [← point_expand p]
  simp only [map_sum, map_smul, X_point]
  apply Finset.sum_le_sum
  intro S _
  apply smul_le_smul_of_nonneg_left _ (hp S)
  intro U
  refine measureReal_mono ?_
  rintro τ ⟨l,s,hl,hq,he,hz,hdis⟩
  exact ⟨l,s,hl,hq,he,fun k hk => hz k (Finset.mem_insert_of_mem hk),
    hdis.mono_right (Finset.subset_insert j T)⟩

theorem X_commute (T : Finset ↥V) (i j : ↥V) : Commute (X hd r T i) (X hd r T j) := by
  apply op_points
  intro S
  change X hd r T i (X hd r T j (point S)) = X hd r T j (X hd r T i (point S))
  rw [X_point, X_point, X_dist, X_dist, push_comm]

theorem X_square (T : Finset ↥V) (i : ↥V) :
    X hd r T i * X hd r T i =
      weighted (chain hd V r hr).P (chain hd V r hr).exit (X hd r T) i * X hd r T i := by
  by_cases hi : i ∈ T
  · rw [X_zero hd r T i hi, mul_zero, mul_zero]
  apply op_points
  intro S
  rw [Module.End.mul_apply, Module.End.mul_apply, X_point, X_dist]
  let c := push i.val (bed S)
  have hc : ∃ n : ℕ, 0 < n ∧ c i.val = .active n := by
    unfold c
    rw [push_here,bed_in]
    split
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  obtain ⟨n,hn,he⟩ := hc
  have h := dist_first i c n T hd r hr (X_dist hd r T) hi he
  rw [ite_eq_right hn.ne'] at h
  have hw : (1 - (chain hd V r hr).sleep) ≠ 0 := by
    rw [sleep_formula]
    exact sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by positivity)).mpr (by linarith)))
  funext U
  apply mul_left_cancel₀ hw
  have hh := congrFun h U
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact hh.trans (add_comm _ _)

theorem update_bed (S : Finset ↥V) (i : ↥V) :
    Function.update (bed S) i.val Cell.sleeping = bed (insert i S) := by
  funext x
  by_cases hx : x = i.val
  · subst x
    simp [bed_in]
  rw [Function.update_of_ne hx]
  by_cases h : x ∈ V
  · have hne : (⟨x,h⟩ : ↥V) ≠ i := fun he => hx (congrArg Subtype.val he)
    simp [bed,h,hne]
  · simp [bed,h]

theorem X_first (T : Finset ↥V) (i : ↥V) (S : Finset ↥V)
    (hi : i ∉ T) (hs : i ∉ S) (hst : Disjoint S T) :
    X hd r T i (point S) = (chain hd V r hr).sleep • point (insert i S) +
      (1 - (chain hd V r hr).sleep) •
        weighted (chain hd V r hr).P (chain hd V r hr).exit (X hd r T) i (point S) := by
  have he : bed S i.val = .active 0 := by rw [bed_in,ite_eq_right hs]
  have hd' : Disjoint (insert i S) T := Finset.disjoint_insert_left.mpr ⟨hi,hst⟩
  rw [X_point, dist_first i (bed S) 0 T hd r hr (X_dist hd r T) hi he,
    ite_eq_left rfl, update_bed, dist_bed hd r T S hst, dist_bed hd r T _ hd']

/-- The actual wired addition operators, including killing at taboo sites. -/
def operators (hd : 0 < d) (V : Finset (Site d)) (r : ℝ≥0) (hr : 0 < r) :
    Operators (chain hd V r hr) where
  X := X hd r
  nonneg := X_nonneg hd r
  zero := X_zero hd r
  restrict := X_restrict hd r
  commute := X_commute hd r
  square := X_square hd r hr
  first := X_first hd r hr

end

end PC005215.Finite.Wired
end

-- WiredProbability
section
open MeasureTheory
open scoped NNReal
namespace PC005215.Finite.Wired

variable {d : ℕ} {V : Finset (Site d)}

theorem dist_mass_eq (hd : 0 < d) (r : ℝ≥0) (c : Site d → Cell)
    (hc : ∀ x ∉ V, c x = .active 0) :
    total (dist hd r (∅ : Finset ↥V) c) = 1 := by
  have he : (⋃ U : Finset ↥V, event ∅ c U) = Fresh.history V c (fun _ _ => True) := by
    ext τ
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨U,xs,s,hr,hs,_⟩
      exact ⟨xs,s,hr,hs,trivial⟩
    · rintro ⟨xs,s,hr,hs,_⟩
      have hout : ∀ x ∉ V, s.cells x = .active 0 := fun x hx =>
        (outside hr hx).trans (hc x hx)
      obtain ⟨U,hU⟩ := stable_is_bed hs hout
      exact ⟨U,xs,s,hr,hs,hU,by simp,by simp⟩
  rw [total_def]
  unfold dist
  rw [← measureReal_iUnion_fintype (f := event (∅ : Finset ↥V) c) (event_disjoint _ c)
    (fun S => event_measurable _ S c),he,Measure.real,Fresh.history_one]
  simp

theorem X_mass_eq (hd : 0 < d) (r : ℝ≥0) (i : ↥V) (p : Vec ↥V) :
    total (X hd r ∅ i p) = total p := by
  conv_lhs => rw [← point_expand p]
  simp only [map_sum,map_smul,X_point,smul_eq_mul]
  rw [total_def p]
  apply Finset.sum_congr rfl
  intro S _
  rw [dist_mass_eq hd r (push i.val (bed S)) (V := V),mul_one]
  intro x hx
  have hi : x ≠ i.val := fun e => hx (e ▸ i.property)
  simp [push_else hi,bed,hx]

/-- An exterior active input does not affect a stabilization inside the domain. -/
theorem stabilize_congr {τ : Stacks d} {η ξ : InitialConfig d} {xs : List (Site d)}
    (he : ∀ x ∈ V, η x = ξ x) (hs : Stabilizes V τ η xs) :
    Stabilizes V τ ξ xs := by
  obtain ⟨s,hr,hstop⟩ := hs
  have hx := mem_domain_of_run hr
  obtain ⟨t,ht,hu⟩ := replay_initial (ξ := ξ) hr hx (fun y hy => (he y (hx y hy)).le)
  refine ⟨t,ht,?_⟩
  intro x hx
  have hr' := run_consistent hr x hx
  rw [he x hx,hu,run_consistent ht x hx] at hr'
  rw [Option.some.inj hr']
  exact hstop x hx

theorem union_active (T : Finset ↥V) (η ξ : InitialConfig d)
    (he : ∀ x ∈ V, η x = ξ x) (ho : ∀ x ∉ V, ξ x = 0) :
    (⋃ U, event T (fun x => .active (ξ x)) U) =
    {τ | ∃ xs, Stabilizes V τ η xs ∧ ∀ i ∈ T, xs.count i.val = 0} := by
  ext τ
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨U,xs,s,hr,hs,_,hzero,_⟩
    refine ⟨xs,stabilize_congr (fun x hx => (he x hx).symm) ⟨s,hr,hs⟩,?_⟩
    intro i hi
    rw [← run_initial_used (η := ξ) hr, hzero i hi]
  · rintro ⟨xs,hs,hzero⟩
    obtain ⟨s,hr,hstop⟩ := stabilize_congr he hs
    have hout : ∀ x ∉ V, s.cells x = .active 0 := by
      intro x hx
      rw [outside hr hx]
      simp [initialState,ho x hx]
    obtain ⟨U,hU⟩ := stable_is_bed hstop hout
    have hn (i : ↥V) (hi : i ∈ T) : s.used i.val = 0 := by
      rw [run_initial_used hr, hzero i hi]
    refine ⟨U,xs,s,hr,hstop,hU,hn,Finset.disjoint_left.mpr ?_⟩
    intro i hmem hi
    have hv := run_consistent hr i.val i.property
    rw [hn i hi,localRun,hU,bed_in,ite_eq_left hmem] at hv
    cases hv

theorem total_active (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (η ξ : InitialConfig d)
    (he : ∀ x ∈ V, η x = ξ x) (ho : ∀ x ∉ V, ξ x = 0) :
    total (dist hd r T (fun x => .active (ξ x))) =
      (stackLaw hd r).real {τ | ∃ xs, Stabilizes V τ η xs ∧ ∀ i ∈ T, xs.count i.val = 0} := by
  rw [← union_active T η ξ he ho, total_def]
  exact (measureReal_iUnion_fintype (f := event T _) (event_disjoint T _)
    (fun U => event_measurable T U _)).symm

end PC005215.Finite.Wired
end

-- HarmonicInput
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic

open PC005215.Finite PC005215.Finite.Wired

noncomputable section

variable {d : ℕ} (hd : 0 < d) (r : ℝ≥0)

def settled (V : Finset (Site d)) (x : Site d) (η : InitialConfig d) : ℝ :=
  extend V (fun i => occupancy i (Wired.dist hd r ∅ (activeOn V η))) x

def unvisited (V : Finset (Site d)) (x : Site d) (η : InitialConfig d) : ℝ :=
  extend V (fun i => total (Wired.dist hd r {i} (activeOn V η))) x

theorem compare_inputs (hr : 0 < r) (V : Finset (Site d)) {η ξ : InitialConfig d}
    (h : ∀ x ∈ V, η x ≤ ξ x) (n : ℕ) :
    (n : ℝ) * ((∑ x ∈ V, settled hd r V x η) +
      ((r:ℝ) / (1 + (r:ℝ))) * (∑ x ∈ V, unvisited hd r V x η)) ≤
      (n : ℝ) * (∑ x ∈ V, (ξ x : ℝ)) + V.card + penalty d n *
        (∑ x ∈ V, unvisited hd r V x ξ) := by
  let A := operators hd V r hr
  have hA : Linked A hd r := linked_X rfl
  have hl (i : ↥V) : (particles V η).count i ≤ (particles V ξ).count i := by
    rw [particles_count, particles_count]
    exact h i.val i.property
  have hm (i) (p : Vec ↥V) (hp : 0 ≤ p) : total (A.X ∅ i p) ≤ total p :=
    X_mass_le hd r ∅ i p hp
  have ha (i : ↥V) : (∑ w, occupancy w (A.applyList ∅ (i :: particles V ξ) (point ∅))) ≤
      (∑ w, occupancy w (A.applyList ∅ (particles V ξ) (point ∅))) + 1 := by
    rw [hA.applyList_eq, listCells_cons, particles_cells, hA.applyList_active]
    exact occupancy_push_le hd r (restrictInput V ξ) i
  have he := compare_lists hd rfl A hm hl ha n
  simp only [hA.applyList_active, sleep_formula] at he
  have hb : (∑ i : ↥V, occupancy i (Wired.dist hd r ∅ (activeOn V ξ))) ≤
      ∑ x ∈ V, (ξ x : ℝ) := by
    apply (occupancy_sum_le hd r V (restrictInput V ξ)).trans
    apply Finset.sum_le_sum
    intro x hx
    simp [restrictInput, hx]
  have hc := he.trans (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)) _) _)
  simp only [settled, unvisited]
  rw [← Finset.sum_finset_coe (fun x => extend V _ x),
    ← Finset.sum_finset_coe (fun x => extend V _ x),
    ← Finset.sum_finset_coe (fun x => extend V _ x)]
  simp only [extend_coe]
  exact hc

theorem measurable_activeOn (V : Finset (Site d)) (F : (Site d → Cell) → ℝ) :
    Measurable (fun η => F (activeOn V η)) := by
  let G (l : ↥V → ℕ) := F (fun x => if h : x ∈ V then Cell.active (l ⟨x,h⟩) else .active 0)
  have he : (fun η => F (activeOn V η)) = fun η => G (fun i => η i.val) := by
    funext η
    apply congrArg F
    funext x
    by_cases h : x ∈ V <;> simp [activeOn, restrictInput, initialState, h]
  rw [he]
  have hm : Measurable (fun η : InitialConfig d => fun i : ↥V => η i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact (measurable_of_countable G).comp hm

theorem settled_mem (V : Finset (Site d)) (x : Site d) (η : InitialConfig d) :
    settled hd r V x η ∈ Set.Icc (0 : ℝ) 1 := by
  unfold settled extend
  split
  · exact ⟨occupancy_nonneg _ (fun _ => measureReal_nonneg),
      (occupancy_le_total _ (fun _ => measureReal_nonneg)).trans (dist_mass_le hd r _ _)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem unvisited_mem (V : Finset (Site d)) (x : Site d) (η : InitialConfig d) :
    unvisited hd r V x η ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unvisited extend
  split
  · exact ⟨total_nonneg (fun _ => measureReal_nonneg),dist_mass_le hd r _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

variable (ν : ProbabilityMeasure (InitialConfig d))

theorem integrable_settled (V : Finset (Site d)) (x : Site d) :
    Integrable (settled hd r V x) (ν : Measure _) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun η => ?_)
  · exact (measurable_activeOn V (fun c =>
      extend V (fun i => occupancy i (Wired.dist hd r ∅ c)) x)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (settled_mem hd r V x η).1]
    exact (settled_mem hd r V x η).2

theorem integrable_unvisited (V : Finset (Site d)) (x : Site d) :
    Integrable (unvisited hd r V x) (ν : Measure _) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun η => ?_)
  · exact (measurable_activeOn V (fun c =>
      extend V (fun i => total (Wired.dist hd r {i} c)) x)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (unvisited_mem hd r V x η).1]
    exact (unvisited_mem hd r V x η).2

def meanSettled (V : Finset (Site d)) (x : Site d) : ℝ :=
  ∫ η, settled hd r V x η ∂(ν : Measure _)

def meanUnvisited (V : Finset (Site d)) (x : Site d) : ℝ :=
  ∫ η, unvisited hd r V x η ∂(ν : Measure _)

theorem meanSettled_bound (V : Finset (Site d)) (x : Site d) :
    |meanSettled hd r ν V x| ≤ 1 := by
  have h := integral_mono (integrable_settled hd r ν V x) (integrable_const 1)
    (fun η => (settled_mem hd r V x η).2)
  unfold meanSettled
  rw [abs_of_nonneg (integral_nonneg fun η => (settled_mem hd r V x η).1)]
  simpa using h

theorem meanUnvisited_bound (V : Finset (Site d)) (x : Site d) :
    |meanUnvisited hd r ν V x| ≤ 1 := by
  have h := integral_mono (integrable_unvisited hd r ν V x) (integrable_const 1)
    (fun η => (unvisited_mem hd r V x η).2)
  unfold meanUnvisited
  rw [abs_of_nonneg (integral_nonneg fun η => (unvisited_mem hd r V x η).1)]
  simpa using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_pull {f : Ω → InitialConfig d} {ν : ProbabilityMeasure (InitialConfig d)}
    (hf : MeasurePreserving f μ (ν : Measure _)) {g : InitialConfig d → ℝ}
    (hg : Integrable g (ν : Measure _)) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂(ν : Measure _) := by
  have h := hg.aestronglyMeasurable
  rw [← hf.map_eq] at h ⊢
  exact (integral_map hf.measurable.aemeasurable h).symm

theorem site_mean (h : IsErgodicInitialLaw ν) (x : Site d) :
    Integrable (fun η : InitialConfig d => (η x : ℝ)) (ν : Measure _) ∧
    (∫ η, (η x : ℝ) ∂(ν : Measure (InitialConfig d))) = density ν := by
  have h1 := (h.1 x).integrable_comp h.2.2.aestronglyMeasurable
  have h2 := integral_pull (ν := ν) (h.1 x) h.2.2
  simpa [Function.comp_def, particlesAtOrigin, translate, density] using And.intro (h1.mpr h.2.2) h2

theorem coupled_sum {f : Ω → InitialConfig d} {ν : ProbabilityMeasure (InitialConfig d)}
    (hf : MeasurePreserving f μ (ν : Measure _)) (V : Finset (Site d))
    {g : Site d → InitialConfig d → ℝ}
    (hg : ∀ x, Integrable (g x) (ν : Measure _)) :
    Integrable (fun ω => ∑ x ∈ V, g x (f ω)) μ ∧
    (∫ ω, ∑ x ∈ V, g x (f ω) ∂μ) = ∑ x ∈ V, ∫ η, g x η ∂(ν : Measure _) := by
  have hh := integrable_finsetSum V (fun x _ => hg x)
  refine ⟨(hf.integrable_comp hh.aestronglyMeasurable).mpr hh, ?_⟩
  exact (integral_pull hf hh).trans (integral_finsetSum V fun x _ => hg x)

variable {ν} [IsProbabilityMeasure μ]

/-- The laws need only admit a coupling in the indicated order. -/
theorem compare_laws (hr : 0 < r) {ν' : ProbabilityMeasure (InitialConfig d)}
    {η ξ : Ω → InitialConfig d} (hη : MeasurePreserving η μ (ν : Measure _))
    (hξ : MeasurePreserving ξ μ (ν' : Measure _)) (he : IsErgodicInitialLaw ν')
    (hle : ∀ᵐ ω ∂μ, η ω ≤ ξ ω) {V : Finset (Site d)} (hv : V.Nonempty) (n : ℕ) :
    (n : ℝ) * ((∑ x ∈ V, meanSettled hd r ν V x) / V.card +
      ((r:ℝ) / (1 + (r:ℝ))) * ((∑ x ∈ V, meanUnvisited hd r ν V x) / V.card)) ≤
      (n : ℝ) * density ν' + 1 + penalty d n *
        ((∑ x ∈ V, meanUnvisited hd r ν' V x) / V.card) := by
  obtain ⟨hu,eu⟩ := coupled_sum hη V (integrable_settled hd r ν V)
  obtain ⟨hb,eb⟩ := coupled_sum hη V (integrable_unvisited hd r ν V)
  obtain ⟨hy,ey⟩ := coupled_sum hξ V (integrable_unvisited hd r ν' V)
  obtain ⟨hz,ez⟩ := coupled_sum hξ V (g := fun x t => (t x : ℝ))
    (fun x => (site_mean ν' he x).1)
  have h := integrate_bound (V := V) (s := ((r:ℝ) / (1 + (r:ℝ)))) hu hz hb hy n
    (hle.mono fun ω hw => compare_inputs hd r hr V (η := η ω) (ξ := ξ ω) (fun x _ => hw x) n)
  rw [eu,ez,eb,ey] at h
  have hcard : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hv).ne'
  have h' := average_bound hv n h
  have ee (x : Site d) := (site_mean ν' he x).2
  simp only [ee,Finset.sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hcard] at h'
  exact h'

end
end PC005215.Harmonic
end

-- HarmonicBulk
section
open Filter Topology MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic

noncomputable section

variable {d : ℕ}

def box (d n : ℕ) : Finset (Site d) :=
  Finset.Icc (fun _ : Fin d => -(n:ℤ)) (fun _ => (n:ℤ))

@[simp] theorem mem_box {x : Site d} {n : ℕ} :
    x ∈ box d n ↔ (∀ i, -(n:ℤ) ≤ x i) ∧ (∀ i, x i ≤ (n:ℤ)) := by
  rw [box,Finset.mem_Icc]
  rfl

theorem box_nonempty (d n : ℕ) : (box d n).Nonempty := by
  exact ⟨0, mem_box.mpr ⟨fun _ => neg_nonpos.mpr (by simp), fun _ => by simp⟩⟩

theorem box_card (d n : ℕ) : (box d n).card = (2 * n + 1) ^ d := by
  simp only [box, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  omega

theorem box_mono (d : ℕ) : Monotone (box d) := by
  intro m n h x hx
  obtain ⟨hl,hu⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨fun i => (neg_le_neg (Int.ofNat_le.mpr h)).trans (hl i),
    fun i => (hu i).trans (Int.ofNat_le.mpr h)⟩

theorem box_cofinal (S : Finset (Site d)) : ∃ m, S ⊆ box d m := by
  let h (x : Site d) := Finset.univ.sup (fun i => (x i).natAbs)
  refine ⟨S.sup h, ?_⟩
  intro x hx
  have hh (i : Fin d) : (x i).natAbs ≤ S.sup h :=
    (Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := h) hx)
  apply mem_box.mpr
  constructor <;> intro i <;> have := hh i <;> omega

theorem box_tendsto (d : ℕ) : Tendsto (box d) atTop atTop :=
  tendsto_atTop.2 fun S => by
    obtain ⟨m,hm⟩ := box_cofinal S
    exact (eventually_ge_atTop m).mono fun _ h => hm.trans (box_mono d h)

theorem box_interior {m n : ℕ} (h : m ≤ n) {x : Site d} (hx : x ∈ box d (n-m)) :
    box d m ⊆ (box d n).image (fun y => y - x) := by
  intro z hz
  refine Finset.mem_image.mpr ⟨z + x, ?_, add_sub_cancel_right z x⟩
  obtain ⟨hl,hu⟩ := mem_box.mp hx
  obtain ⟨gl,gu⟩ := mem_box.mp hz
  apply mem_box.mpr
  constructor
  · intro i
    simp only [Pi.add_apply]
    have := hl i
    have := gl i
    omega
  · intro i
    simp only [Pi.add_apply]
    have := hu i
    have := gu i
    omega

theorem box_ratio (d m : ℕ) :
    Tendsto (fun n => ((box d (n-m)).card : ℝ) / (box d n).card) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 2 * (n:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
      (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) tendsto_natCast_atTop_atTop
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (h.const_div_atTop (2 * (m:ℝ)))
  have hp := hh.pow d
  rw [sub_zero, one_pow] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  simp only [box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_sub hn, ← div_pow]
  congr 1
  field_simp
  ring

theorem box_boundary (d m : ℕ) :
    Tendsto (fun n => (((box d n) \ (box d (n-m))).card : ℝ) / (box d n).card)
      atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub (box_ratio d m)
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards with n
  have hs := box_mono d (Nat.sub_le n m)
  have hn : 0 < ((box d n).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (box_nonempty d n)
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), sub_div,
    div_self hn.ne']

/-- Interior sites see the same center estimate on translated domains.
Only a uniform bound is needed near the boundary. -/
theorem bulk_limit {f : Finset (Site d) → Site d → ℝ} {a : ℝ}
    (hf : ∀ V x, |f V x| ≤ 1)
    (ht : ∀ V x, x ∈ V → f V x = f (V.image (fun y => y - x)) 0)
    (hc : Tendsto (fun V => f V 0) atTop (𝓝 a)) :
    Tendsto (fun n => (∑ x ∈ box d n, f (box d n) x) / (box d n).card) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hhalf : 0 < ε/2 := by positivity
  obtain ⟨S,hS⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc _ hhalf)
  obtain ⟨m,hm⟩ := box_cofinal S
  have hb := (box_boundary d m).mul_const (1 + |a|)
  rw [zero_mul] at hb
  filter_upwards [eventually_ge_atTop m, hb.eventually (gt_mem_nhds hhalf)] with n hn he
  let V := box d n
  let U := box d (n-m)
  have hU : U ⊆ V := box_mono d (Nat.sub_le n m)
  have hv : 0 < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (box_nonempty d n)
  let g (x : Site d) := |f V x - a|
  have h₁ : (∑ x ∈ U, g x) ≤ V.card * (ε / 2) := by
    calc
      _ ≤ ∑ _x ∈ U, ε / 2 := by
        apply Finset.sum_le_sum
        intro x hx
        have h := hS _ (hm.trans (box_interior hn hx))
        rw [Real.dist_eq] at h
        unfold g
        rw [ht V x (hU hx)]
        exact h.le
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hU) hhalf.le
  have h₂ : (∑ x ∈ V \ U, g x) < V.card * (ε / 2) := by
    calc
      _ ≤ ∑ _x ∈ V \ U, (1 + |a|) := Finset.sum_le_sum fun x _ =>
        (abs_sub _ _).trans (add_le_add_left (hf V x) _)
      _ < _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        change (↑(V \ U).card : ℝ) / V.card * (1 + |a|) < ε / 2 at he
        rw [div_mul_eq_mul_div] at he
        exact ((div_lt_iff₀ hv).mp he).trans_eq (mul_comm _ _)
  have hh : (∑ x ∈ V, g x) < ε * V.card := by
    rw [← Finset.sum_sdiff hU]
    linarith only [h₁,h₂]
  rw [Real.dist_eq, div_sub' hv.ne', abs_div, abs_of_pos hv, div_lt_iff₀ hv]
  have heq : (V.card:ℝ) * a = ∑ _x ∈ V, a := by rw [Finset.sum_const, nsmul_eq_mul]
  change |(∑ x ∈ V, f V x) - (V.card:ℝ) * a| < _
  rw [heq, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hh

/-- The terminal mean in a finite volume is bounded by the initial
mean. This estimate uses no comparison between initial laws. -/
theorem meanSettled_volume_le (hd : 0 < d) (r : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d)) (hν : IsErgodicInitialLaw ν)
    {V : Finset (Site d)} (hv : V.Nonempty) :
    (∑ x ∈ V, meanSettled hd r ν V x) / V.card ≤ density ν := by
  have hV : 0 < (V.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hv
  rw [div_le_iff₀ hV]
  have hu := integrable_finsetSum V (fun x _ => integrable_settled hd r ν V x)
  have hz := integrable_finsetSum V (fun x _ => (site_mean ν hν x).1)
  have he : (∫ η, ∑ x ∈ V, settled hd r V x η ∂(ν : Measure (InitialConfig d))) ≤
      ∫ η, ∑ x ∈ V, (η x : ℝ) ∂(ν : Measure (InitialConfig d)) := by
    apply integral_mono hu hz
    intro η
    simp only [settled]
    rw [← Finset.sum_finset_coe (fun x => extend V _ x)]
    simp only [extend_coe]
    refine (occupancy_sum_le hd r V (Finite.Wired.restrictInput V η)).trans ?_
    apply Finset.sum_le_sum
    intro x hx
    simp [Finite.Wired.restrictInput,hx]
  rw [integral_finsetSum V (fun x _ => integrable_settled hd r ν V x),
    integral_finsetSum V (fun x _ => (site_mean ν hν x).1)] at he
  have ee (x : Site d) := (site_mean ν hν x).2
  simp only [ee,Finset.sum_const,nsmul_eq_mul] at he
  rw [mul_comm]
  exact he

theorem meanSettled_limit_le (hd : 0 < d) (r : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d)) (hν : IsErgodicInitialLaw ν)
    (hs : ∀ V x, x ∈ V → meanSettled hd r ν V x =
      meanSettled hd r ν (V.image (fun y => y - x)) 0)
    {a : ℝ} (hc : Tendsto (fun V => meanSettled hd r ν V 0) atTop (𝓝 a)) :
    a ≤ density ν :=
  le_of_tendsto (bulk_limit (meanSettled_bound hd r ν) hs hc)
    (Eventually.of_forall fun n => meanSettled_volume_le hd r ν hν (box_nonempty d n))

theorem coupled_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)
    {ν ν' : ProbabilityMeasure (InitialConfig d)} {η ξ : Ω → InitialConfig d}
    (hη : MeasurePreserving η μ (ν : Measure _))
    (hξ : MeasurePreserving ξ μ (ν' : Measure _)) (he : IsErgodicInitialLaw ν')
    (hle : ∀ᵐ ω ∂μ, η ω ≤ ξ ω) {b : ℝ}
    (hb : ∀ V x, x ∈ V → b ≤ meanUnvisited hd r ν V x)
    (hs : ∀ V x, x ∈ V → meanSettled hd r ν V x =
      meanSettled hd r ν (V.image (fun y => y - x)) 0)
    (hu : ∀ V x, x ∈ V → meanUnvisited hd r ν' V x =
      meanUnvisited hd r ν' (V.image (fun y => y - x)) 0)
    {a : ℝ} (hc : Tendsto (fun V => meanSettled hd r ν V 0) atTop (𝓝 a))
    (hρ : density ν ≤ a)
    (ha : Tendsto (fun V => meanUnvisited hd r ν' V 0) atTop (𝓝 0)) :
    ((r:ℝ) / (1 + (r:ℝ))) * b ≤ density ν' - density ν := by
  apply limit_bound (v := fun _ => density ν')
    (q := fun k => (∑ x ∈ box d k, meanUnvisited hd r ν (box d k) x) / (box d k).card)
    d (by positivity) (bulk_limit (meanSettled_bound hd r ν) hs hc)
    (fun _ => by linarith only [hρ]) _ (bulk_limit (meanUnvisited_bound hd r ν') hu ha)
    (fun k n => compare_laws hd r hr hη hξ he hle (box_nonempty d k) n)
  intro k
  have hv : 0 < ((box d k).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (box_nonempty d k)
  rw [le_div_iff₀ hv,mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (hb _)

end
end PC005215.Harmonic
end

-- Shifts
section
namespace PC005215

variable {d : ℕ}

def shiftStacks (a : Site d) (τ : Stacks d) : Stacks d :=
  fun i => τ (i.1 + a, i.2)

def shiftSample (a : Site d) : InitialConfig d × Stacks d → InitialConfig d × Stacks d :=
  Prod.map (translate a) (shiftStacks a)

@[simp] theorem shiftStacks_apply (a : Site d) (τ : Stacks d) (x : Site d) (k : ℕ) :
    shiftStacks a τ (x,k) = τ (x+a,k) := rfl

@[simp] theorem shiftSample_fst (a : Site d) (w : InitialConfig d × Stacks d) :
    (shiftSample a w).1 = translate a w.1 := rfl

@[simp] theorem shiftSample_snd (a : Site d) (w : InitialConfig d × Stacks d) :
    (shiftSample a w).2 = shiftStacks a w.2 := rfl

end PC005215
end

-- ShiftLaw
section
open MeasureTheory
open scoped NNReal

namespace PC005215

variable {d : ℕ}

@[fun_prop] theorem measurable_shiftStacks (a : Site d) : Measurable (shiftStacks a) :=
  Measurable.of_eval fun i => measurable_pi_apply (i.1+a,i.2)

@[fun_prop] theorem measurable_shiftSample (a : Site d) : Measurable (shiftSample a) :=
  (show Measurable (translate a) from
    Measurable.of_eval fun x => measurable_pi_apply (x+a)).prodMap (measurable_shiftStacks a)

theorem shiftStacks_preserving (hd : 0 < d) (r : ℝ≥0) (a : Site d) :
    MeasurePreserving (shiftStacks a) (stackLaw hd r) (stackLaw hd r) := by
  refine ⟨measurable_shiftStacks a, ?_⟩
  have inj : Function.Injective (fun i : Site d × ℕ => (i.1+a,i.2)) := by
    rintro ⟨x,k⟩ ⟨y,l⟩ h
    simpa using h
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ => (instructionPMF hd r).toMeasure) inj

theorem shiftSample_preserving (hd : 0 < d) (r : ℝ≥0)
    {ν : ProbabilityMeasure (InitialConfig d)} (h : IsErgodicInitialLaw ν) (a : Site d) :
    MeasurePreserving (shiftSample a) ((ν : Measure _).prod (stackLaw hd r))
      ((ν : Measure _).prod (stackLaw hd r)) :=
  (h.1 a).prod (shiftStacks_preserving hd r a)

end PC005215
end

-- ShiftRun
section
namespace PC005215

variable {d : ℕ} {D E : Set (Site d)}

def shiftState (a : Site d) (s : State d) : State d :=
  ⟨fun x => s.cells (x+a), fun x => s.used (x+a)⟩

theorem neighbor_shift (x a : Site d) (i : Fin d) (b : Bool) :
    neighbor (x+a) i b = neighbor x i b + a := by
  funext k
  by_cases h : k = i
  · subst k
    simp [neighbor,add_right_comm]
  · simp [neighbor,h]

private theorem shift_update {β : Type} (a x : Site d) (f : Site d → β) (b : β) :
    Function.update (fun y => f (y+a)) x b = fun y => Function.update f (x+a) b (y+a) :=
  (Function.update_comp_eq_of_injective f (f := fun y => y+a)
    (fun _ _ h => add_right_cancel h) x b).symm

theorem topple_shift (a : Site d) (h : ∀ y, y ∈ D ↔ y+a ∈ E) (τ : Stacks d)
    (s : State d) (x : Site d) :
    topple D (shiftStacks a τ) (shiftState a s) x =
      (topple E τ s (x+a)).map (shiftState a) := by
  classical
  unfold topple
  by_cases hx : x+a ∈ E
  · simp only [h, hx, ↓reduceIte, shiftState, shiftStacks_apply]
    cases s.cells (x+a) with
    | sleeping => rfl
    | active n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases τ (x+a, s.used (x+a)) with
        | none =>
          by_cases hn : n = 0 <;> simp only [hn, ↓reduceIte, shift_update, Option.map_some, shiftState]
        | some j =>
          obtain ⟨i,b⟩ := j
          by_cases hy : neighbor x i b + a ∈ E <;>
            simp only [neighbor_shift, hy, ↓reduceIte, shift_update, Option.map_some, shiftState]
  · simp only [h, hx, ↓reduceIte, Option.map_none]

theorem run_shift (a : Site d) (h : ∀ y, y ∈ D ↔ y+a ∈ E) (τ : Stacks d)
    (xs : List (Site d)) (s : State d) :
    run D (shiftStacks a τ) xs (shiftState a s) =
      (run E τ (xs.map (fun y => y+a)) s).map (shiftState a) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run,List.map_cons,topple_shift a h]
    cases topple E τ s (x+a) with
    | none => rfl
    | some t => exact ih t

theorem run_shift_initial (a : Site d) (h : ∀ y, y ∈ D ↔ y+a ∈ E) (τ : Stacks d)
    (xs : List (Site d)) (η : InitialConfig d) :
    run D (shiftStacks a τ) xs (initialState (translate a η)) =
      (run E τ (xs.map (fun y => y+a)) (initialState η)).map (shiftState a) :=
  run_shift a h τ xs (initialState η)

theorem count_shift (a x : Site d) (xs : List (Site d)) :
    (xs.map (fun y => y+a)).count (x+a) = xs.count x :=
  List.count_map_of_injective xs (fun y => y+a) (fun _ _ h => add_right_cancel h) x

theorem run_shift_isSome (a : Site d) (h : ∀ y, y ∈ D ↔ y+a ∈ E)
    (w : InitialConfig d × Stacks d) (xs : List (Site d)) :
    (run D (shiftSample a w).2 xs (initialState (shiftSample a w).1)).isSome ↔
      (run E w.2 (xs.map (fun y => y+a)) (initialState w.1)).isSome := by
  rw [shiftSample_snd,shiftSample_fst,run_shift_initial a h,Option.isSome_map]

theorem exists_count_shift (a x : Site d) (h : ∀ y, y ∈ D ↔ y+a ∈ E)
    (w : InitialConfig d × Stacks d) (P : ℕ → Prop) :
    (∃ xs : List (Site d), P (xs.count x) ∧
      (run D (shiftSample a w).2 xs (initialState (shiftSample a w).1)).isSome) ↔
    (∃ xs : List (Site d), P (xs.count (x+a)) ∧
      (run E w.2 xs (initialState w.1)).isSome) := by
  constructor
  · rintro ⟨xs,hx,hl⟩
    exact ⟨xs.map (fun y => y+a), by rwa [count_shift], (run_shift_isSome a h w xs).mp hl⟩
  · rintro ⟨xs,hx,hl⟩
    have he : ((xs.map (fun y => y-a)).map (fun y => y+a)) = xs := by
      simp [List.map_map, Function.comp_def]
    refine ⟨xs.map (fun y => y-a), ?_, ?_⟩
    · rw [← count_shift a, he]
      exact hx
    · rwa [run_shift_isSome a h w, he]

end PC005215
end

-- LegalEvents
section
open Filter MeasureTheory Topology
namespace PC005215

variable {d : ℕ}

private theorem next_at {D : Set (Site d)} {τ τ' : Stacks d} {x y : Site d}
    {s s' : State d}
    (c : s'.cells x = s.cells x) (u : s'.used x = s.used x)
    (j : τ' (x, s.used x) = τ (x, s.used x))
    (cy : s'.cells y = s.cells y) (uy : s'.used y = s.used y) :
    (topple D τ' s' x).isSome = (topple D τ s x).isSome ∧
    ((topple D τ' s' x).getD s').cells y = ((topple D τ s x).getD s).cells y ∧
    ((topple D τ' s' x).getD s').used y = ((topple D τ s x).getD s).used y := by
  classical
  unfold topple
  simp only [c, u, j]
  by_cases hx : x ∈ D
  · simp only [hx, ↓reduceIte]
    cases s.cells x with
    | sleeping => exact ⟨rfl, cy, uy⟩
    | active n =>
      cases n with
      | zero => exact ⟨rfl, cy, uy⟩
      | succ n =>
        cases τ (x, s.used x) with
        | none =>
          by_cases hn : n = 0 <;>
            simp [hn, Function.update_apply, cy, uy]
        | some e =>
          rcases e with ⟨i,b⟩
          by_cases h : neighbor x i b ∈ D <;> by_cases h' : y = neighbor x i b
          all_goals simp [h, Function.update_apply, uy, h']
          all_goals first | subst y; simp_all | simp_all
  · simp [hx, cy, uy]

theorem legal_eventually {α : Type*} {l : Filter α}
    (D : Set (Site d)) {τ : Stacks d} {T : α → Stacks d}
    (ht : ∀ j, ∀ᶠ a in l, T a j = τ j) (xs : List (Site d))
    {s : State d} {S : α → State d}
    (hc : ∀ y, ∀ᶠ a in l, (S a).cells y = s.cells y)
    (hu : ∀ y, ∀ᶠ a in l, (S a).used y = s.used y) :
    ∀ᶠ a in l, (run D (T a) xs (S a)).isSome = (run D τ xs s).isSome := by
  induction xs generalizing s S with
  | nil => exact .of_forall (fun _ => rfl)
  | cons x xs ih =>
    let s₁ := (topple D τ s x).getD s
    let S₁ a := (topple D (T a) (S a) x).getD (S a)
    have step (y : Site d) : ∀ᶠ a in l,
        (topple D (T a) (S a) x).isSome = (topple D τ s x).isSome ∧
        (S₁ a).cells y = s₁.cells y ∧ (S₁ a).used y = s₁.used y := by
      filter_upwards [hc x, hu x, ht (x,s.used x), hc y, hu y] with a c u j cy uy
      exact next_at c u j cy uy
    have he := ih (s := s₁) (S := S₁)
      (fun y => (step y).mono fun _ h => h.2.1) (fun y => (step y).mono fun _ h => h.2.2)
    filter_upwards [step x, he] with a h e
    have eq := h.1
    dsimp only [s₁, S₁] at e
    simp only [run]
    cases ha : topple D (T a) (S a) x <;> cases hb : topple D τ s x
    · rfl
    · simp [ha, hb] at eq
    · simp [ha, hb] at eq
    · rw [ha, hb] at e
      exact e

section
local instance {n : ℕ} : TopologicalSpace (Instruction n) := ⊥
local instance {n : ℕ} : DiscreteTopology (Instruction n) := ⟨rfl⟩
local instance {n : ℕ} : OpensMeasurableSpace (Instruction n) := ⟨fun _ _ => trivial⟩

theorem measurableSet_legal (D : Set (Site d)) (xs : List (Site d)) :
    MeasurableSet {w : InitialConfig d × Stacks d |
      (run D w.2 xs (initialState w.1)).isSome} := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have ht (j) : ∀ᶠ a in 𝓝 w, a.2 j = w.2 j :=
    ((continuous_apply j).comp continuous_snd).tendsto w
      ((isOpen_discrete {w.2 j}).mem_nhds rfl)
  have hc (y) : ∀ᶠ a in 𝓝 w, (initialState a.1).cells y = (initialState w.1).cells y := by
    have h : ∀ᶠ a in 𝓝 w, a.1 y = w.1 y :=
      ((continuous_apply y).comp continuous_fst).tendsto w
        ((isOpen_discrete {w.1 y}).mem_nhds rfl)
    exact h.mono fun _ h => congrArg Cell.active h
  have he := legal_eventually D (T := fun a : InitialConfig d × Stacks d => a.2)
    ht xs (S := fun a => initialState a.1) hc (fun _ => .of_forall fun _ => rfl)
  exact he.mono fun _ h => h.trans hw

end

theorem measurableSet_activity (d : ℕ) : MeasurableSet (activityEvent d) := by
  unfold activityEvent
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun xs => ?_
  by_cases h : k ≤ xs.count x
  · simpa only [h, true_and] using measurableSet_legal Set.univ xs
  · simp [h]

end PC005215
end

-- WiredVisit
section
open MeasureTheory
open scoped NNReal
namespace PC005215.Finite.Wired

variable {d : ℕ} {V : Finset (Site d)}

/-- Unvisited means no legal finite list can topple the specified site. -/
def unvisitedEvent (D : Set (Site d)) (x : Site d) : Set (InitialConfig d × Stacks d) :=
  {w | ∀ l, (run D w.2 l (initialState w.1)).isSome → l.count x = 0}

theorem measurable_unvisitedEvent (D : Set (Site d)) (x : Site d) :
    MeasurableSet (unvisitedEvent D x) := by
  unfold unvisitedEvent
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro l
  by_cases hl : l.count x = 0
  · simp [hl]
  · simp only [hl, imp_false]
    exact (measurableSet_legal D l).compl

theorem unvisited_antitone {D E : Set (Site d)} (hDE : D ⊆ E) (x : Site d) :
    unvisitedEvent E x ⊆ unvisitedEvent D x := by
  intro w hw l hl
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp hl
  have hr := run_isSome_congr (mem_domain_of_run hs)
    (fun y hy => hDE (mem_domain_of_run hs y hy)) (τ := w.2) (η := w.1)
  exact hw l (hr.mp (Option.isSome_iff_exists.mpr ⟨s,hs⟩))

theorem total_activeOn (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (η : InitialConfig d) :
    total (dist hd r T (activeOn V η)) =
      (stackLaw hd r).real {τ | ∃ xs, Stabilizes V τ η xs ∧ ∀ i ∈ T, xs.count i.val = 0} :=
  total_active hd r T η (restrictInput V η)
    (fun x hx => by simp [restrictInput,hx]) (fun x hx => by simp [restrictInput,hx])

theorem total_unvisited (hd : 0 < d) (r : ℝ≥0) (T : Finset ↥V) (η : InitialConfig d) :
    total (dist hd r T (activeOn V η)) =
      (stackLaw hd r).real {τ | ∀ i ∈ T, (η,τ) ∈ unvisitedEvent V i.val} := by
  rw [total_activeOn]
  apply measureReal_congr
  filter_upwards [ae_fair hd r] with τ hf
  apply propext
  constructor
  · rintro ⟨xs,hs,hzero⟩ i hi l hl
    obtain ⟨s,hr⟩ := Option.isSome_iff_exists.mp hl
    exact Nat.eq_zero_of_le_zero ((hs.count_le Set.Subset.rfl le_rfl hr i.val).trans
      (hzero i hi).le)
  · intro h
    obtain ⟨xs,hs⟩ := hf.exists_stabilizing hd V η
    refine ⟨xs,hs,?_⟩
    obtain ⟨s,hr,_⟩ := hs
    exact fun i hi => h i hi xs (Option.isSome_iff_exists.mpr ⟨s,hr⟩)

theorem total_singleton (hd : 0 < d) (r : ℝ≥0) (i : ↥V) (η : InitialConfig d) :
    total (dist hd r {i} (activeOn V η)) =
      (stackLaw hd r).real (Prod.mk η ⁻¹' unvisitedEvent V i.val) := by
  rw [total_unvisited]
  simp only [Finset.mem_singleton, forall_eq]
  rfl

theorem integral_total_singleton (hd : 0 < d) (r : ℝ≥0) (i : ↥V)
    (μ : Measure (InitialConfig d)) [IsFiniteMeasure μ] :
    (∫ η, total (dist hd r {i} (activeOn V η)) ∂μ) =
      (μ.prod (stackLaw hd r)).real (unvisitedEvent V i.val) := by
  have h := measurable_unvisitedEvent V i.val
  simp only [total_singleton,Measure.real]
  rw [Measure.prod_apply h, integral_toReal (measurable_measure_prodMk_left h).aemeasurable
    (Filter.Eventually.of_forall (fun _ => measure_lt_top _ _))]

end PC005215.Finite.Wired
end

-- HarmonicVisit
section
open MeasureTheory Filter Topology
open scoped NNReal

namespace PC005215.Harmonic
open PC005215.Finite.Wired

variable {d : ℕ} (hd : 0 < d) (r : ℝ≥0) (ν : ProbabilityMeasure (InitialConfig d))

theorem meanUnvisited_eq (V : Finset (Site d)) (x : Site d) (hx : x ∈ V) :
    meanUnvisited hd r ν V x =
      ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real (unvisitedEvent V x) := by
  unfold meanUnvisited unvisited extend
  simp only [hx,↓reduceDIte]
  exact integral_total_singleton hd r (⟨x,hx⟩ : ↥V) (ν : Measure (InitialConfig d))

theorem meanUnvisited_le {U V : Finset (Site d)} (h : U ⊆ V)
    {x : Site d} (hx : x ∈ U) :
    meanUnvisited hd r ν V x ≤ meanUnvisited hd r ν U x := by
  rw [meanUnvisited_eq hd r ν V x (h hx),meanUnvisited_eq hd r ν U x hx]
  exact measureReal_mono (unvisited_antitone (show (↑U : Set (Site d)) ⊆ ↑V from h) x)

theorem meanUnvisited_ge (V : Finset (Site d)) (x : Site d) (hx : x ∈ V) :
    ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real (unvisitedEvent Set.univ x) ≤
      meanUnvisited hd r ν V x := by
  rw [meanUnvisited_eq hd r ν V x hx]
  exact measureReal_mono (unvisited_antitone (Set.subset_univ _) x)

theorem iInter_unvisitedEvent (x : Site d) :
    (⋂ V : Finset (Site d), unvisitedEvent V x) = unvisitedEvent Set.univ x := by
  ext w
  rw [Set.mem_iInter]
  constructor
  · intro h l hl
    have hh := run_isSome_congr (τ := w.2) (η := w.1)
      (fun y (_ : y ∈ l) => Set.mem_univ y)
      (E := (↑l.toFinset : Set (Site d))) (fun _ hy => List.mem_toFinset.mpr hy)
    exact h l.toFinset l (hh.mp hl)
  · intro h V
    exact unvisited_antitone (Set.subset_univ _) x h

theorem meanUnvisited_limit (x : Site d) :
    Tendsto (fun V => meanUnvisited hd r ν V x) atTop
      (𝓝 (((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real (unvisitedEvent Set.univ x))) := by
  let μ := (ν : Measure (InitialConfig d)).prod (stackLaw hd r)
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun V : Finset (Site d) => unvisitedEvent V x)
    (fun V => (measurable_unvisitedEvent V x).nullMeasurableSet)
    (fun _ _ h => unvisited_antitone h x) ⟨∅,measure_ne_top _ _⟩
  rw [iInter_unvisitedEvent] at h
  apply ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h).congr'
  filter_upwards [eventually_ge_atTop ({x} : Finset (Site d))] with V hv
  exact (meanUnvisited_eq hd r ν V x (hv (Finset.mem_singleton_self x))).symm

theorem meanUnvisited_activity (ha : activityProbability hd r ν = 1) (x : Site d) :
    Tendsto (fun V => meanUnvisited hd r ν V x) atTop (𝓝 0) := by
  have h := meanUnvisited_limit hd r ν x
  have hz : ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)) (unvisitedEvent Set.univ x) = 0 := by
    apply measure_mono_null _ ((prob_compl_eq_zero_iff (measurableSet_activity d)).mpr ha)
    intro w hw hw'
    obtain ⟨l,hp,hl⟩ := hw' x 1
    rw [hw l hl] at hp
    exact Nat.not_succ_le_zero 0 hp
  simpa only [Measure.real,hz,ENNReal.toReal_zero] using h

/-- The full-space no-visit probability at the origin bounds all finite
unvisited means once their translation identity is available. -/
theorem meanUnvisited_uniform
    (hu : ∀ V x, x ∈ V → meanUnvisited hd r ν V x =
      meanUnvisited hd r ν (V.image (fun y => y - x)) 0) :
    ∀ V x, x ∈ V →
      ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real (unvisitedEvent Set.univ 0) ≤
        meanUnvisited hd r ν V x := by
  intro V x hx
  rw [hu V x hx]
  exact meanUnvisited_ge hd r ν _ _ (Finset.mem_image.mpr ⟨x,hx,sub_self _⟩)

end PC005215.Harmonic
end

-- ShiftVisit
section
open MeasureTheory
open scoped NNReal

namespace PC005215

variable {d : ℕ}

theorem Finite.Wired.unvisitedEvent_shift (a x : Site d) {D E : Set (Site d)}
    (h : ∀ y, y ∈ D ↔ y+a ∈ E) :
    shiftSample a ⁻¹' unvisitedEvent D x = unvisitedEvent E (x+a) := by
  ext w
  have he := not_congr (exists_count_shift a x h w (fun k => k ≠ 0))
  simp only [Set.mem_preimage,unvisitedEvent,Set.mem_ofPred_eq]
  constructor
  · intro hx xs hl
    by_contra hn
    exact he.mp (fun ⟨ys,hne,hy⟩ => hne (hx ys hy)) ⟨xs,hn,hl⟩
  · intro hx xs hl
    by_contra hn
    exact he.mpr (fun ⟨ys,hne,hy⟩ => hne (hx ys hy)) ⟨xs,hn,hl⟩

namespace Harmonic

open PC005215.Finite.Wired

theorem mem_sub_image (V : Finset (Site d)) (x y : Site d) :
    y ∈ V.image (fun z => z-x) ↔ y+x ∈ V := by
  simp only [Finset.mem_image,sub_eq_iff_eq_add,exists_eq_right]

theorem meanUnvisited_shift (hd : 0 < d) (r : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d)) (hν : IsErgodicInitialLaw ν)
    (V : Finset (Site d)) (x : Site d) (hx : x ∈ V) :
    meanUnvisited hd r ν V x = meanUnvisited hd r ν (V.image (fun y => y-x)) 0 := by
  let U := V.image (fun y => y-x)
  have hU : (0 : Site d) ∈ U := (mem_sub_image V x 0).mpr (by simpa)
  rw [meanUnvisited_eq hd r ν V x hx,meanUnvisited_eq hd r ν U 0 hU]
  have he := (shiftSample_preserving hd r hν x).measure_preimage
    (measurable_unvisitedEvent U 0).nullMeasurableSet
  rw [unvisitedEvent_shift x 0 (D := ↑U) (E := ↑V) (mem_sub_image V x),zero_add] at he
  exact congrArg ENNReal.toReal he

end Harmonic
end PC005215
end

-- SmoothFlux
section
namespace PC005215.SmoothFlux

open MeasureTheory

noncomputable section

variable {d : ℕ} {p : ℝ}

def Q (p : ℝ) (n : ℕ) (a : ℕ) : ℝ :=
  -max 0 (p * n - a) ^ 2

def slope (p : ℝ) (n m : ℕ) : ℝ :=
  2 * p * (n - (min m n : ℕ) : ℝ)

theorem Q_bound (hp : 0 ≤ p) (n a : ℕ) : ‖Q p n a‖ ≤ (p * n) ^ 2 := by
  unfold Q
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (le_max_left _ _)
  exact max_le (by positivity) (sub_le_self _ (by positivity))

theorem ineq_in (hp : 0 ≤ p) (n m a : ℕ) :
    Q p n a ≤ -(p * (n - (min m n : ℕ) : ℝ)) ^ 2 +
      slope p n m * (a - p * (min m n : ℕ)) := by
  have h : (0 : ℝ) ≤ p * (n - (min m n : ℕ) : ℝ) :=
    mul_nonneg hp (sub_nonneg.mpr (by exact_mod_cast min_le_right m n))
  unfold Q slope
  have h' := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (p * n - a)) h
  nlinarith only [h', sq_nonneg (max 0 (p * n - a) - p * (n - (min m n : ℕ) : ℝ))]

theorem ineq_out (p : ℝ) (n m : ℕ) (J : ℕ → ℕ) (hJ : Monotone J) :
    -(p * (n - (min m n : ℕ) : ℝ)) ^ 2 + slope p n m * ((J m : ℝ) - p * (min m n : ℕ)) ≤
      Q p n (J m) + ((J (min m n) : ℝ) - p * (min m n : ℕ)) ^ 2 := by
  have h : -(p * n - (J (min m n) : ℝ)) ^ 2 ≤ Q p n (J m) := by
    unfold Q
    rw [neg_le_neg_iff]
    rcases le_total (p * n - (J m : ℝ)) 0 with l | r
    · rw [max_eq_left l]
      simpa using sq_nonneg (p * n - (J (min m n) : ℝ))
    · rw [max_eq_right r]
      apply pow_le_pow_left₀ r
      exact sub_le_sub_left (by exact_mod_cast hJ (min_le_left m n)) _
  have e : slope p n m * (J m : ℝ) = slope p n m * (J (min m n) : ℝ) := by
    rcases le_total m n with l | r
    · rw [min_eq_left l]
    · simp [slope, min_eq_right r]
  unfold slope at *
  nlinarith only [e,h]

def error (p : ℝ) (n : ℕ) (τ : Stacks d) (x : Site d) (m : ℕ) (e : Direction d) : ℝ :=
  ((jumpCount τ x e (min m n) : ℝ) - p * (min m n : ℕ)) ^ 2

/-- A bounded directed flow controls the mass discrepancy at a single site.
Only its outgoing edges incur an error. -/
theorem net {τ : Stacks d} {η : InitialConfig d} {v : Site d → ℕ} {c : Site d → Cell}
    (ht : ExactTerminal τ η v c) (hp : 0 ≤ p) (n : ℕ) (x : Site d) :
    slope p n (v x) * ((η x : ℝ) - (c x).mass) ≤
      ∑ e, (Q p n (prefixFlow τ v x e) - Q p n (prefixFlow τ v (source x e) e) +
        error p n τ x (v x) e) := by
  have cap : (η x : ℝ) + (∑ e, (prefixFlow τ v (source x e) e : ℝ)) =
      (c x).mass + ∑ e, (prefixFlow τ v x e : ℝ) := by
    exact_mod_cast ht.capacity x
  have eq : (η x : ℝ) - (c x).mass =
      ∑ e, ((prefixFlow τ v x e : ℝ) - prefixFlow τ v (source x e) e) := by
    rw [Finset.sum_sub_distrib]
    linarith only [cap]
  rw [eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have h := ineq_out p n (v x) _ (jumpCount_mono τ x e)
  have h' := ineq_in hp n (v x) (prefixFlow τ v (source x e) e)
  unfold error prefixFlow at *
  linarith only [h,h']

end
end PC005215.SmoothFlux
end

-- StopPrefix
section
open MeasureTheory
namespace PC005215.SmoothFlux

variable {d : ℕ}

abbrev Sample (d : ℕ) := InitialConfig d × Stacks d

/-- The event that some legal schedule can use the entry at zero-based index n. -/
def demand (x : Site d) (n : ℕ) : Set (Sample d) :=
  {w | ∃ xs : List (Site d), n < xs.count x ∧
    (run Set.univ w.2 xs (initialState w.1)).isSome}

theorem measurable_demand (x : Site d) (n : ℕ) : MeasurableSet (demand x n) := by
  unfold demand
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro xs
  by_cases h : n < xs.count x
  · simpa only [h, true_and] using measurableSet_legal Set.univ xs
  · simp [h]

theorem demand_mono {x : Site d} {j k : ℕ} (h : j ≤ k) : demand x k ⊆ demand x j := by
  rintro _ ⟨xs,hx,hr⟩
  exact ⟨xs,lt_of_le_of_lt h hx,hr⟩

theorem replay_until {τ τ' : Stacks d} {s t : State d} {xs : List (Site d)}
    {x : Site d} {n : ℕ} (hr : run Set.univ τ xs s = some t)
    (hbefore : s.used x ≤ n) (hafter : n < t.used x)
    (he : ∀ i ≠ (x,n), τ' i = τ i) :
    ∃ ys u, run Set.univ τ' ys s = some u ∧ n < u.used x := by
  induction xs generalizing s with
  | nil =>
    have h : s = t := Option.some.inj hr
    subst t
    exact False.elim ((Nat.not_lt_of_ge hbefore) hafter)
  | cons y ys ih =>
    simp only [run, Option.bind_eq_some_iff] at hr
    obtain ⟨b, hb, ht⟩ := hr
    obtain ⟨hy, hready, hu, _⟩ := topple_spec hb
    by_cases h : (y, s.used y) = (x,n)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨c,hc⟩ := topple_exists (τ := τ') hy hready
      exact ⟨[y],c,by simp [run,hc],by rw [(topple_spec hc).2.2.1,Function.update_self]; omega⟩
    have hb' : topple Set.univ τ' s y = some b := by
      unfold topple at hb ⊢
      rw [he _ h]
      exact hb
    have hu' : b.used x ≤ n := by
      rw [hu, Function.update_apply]
      by_cases heq : x = y
      · subst y
        simp only [Prod.mk.injEq, true_and] at h
        simp only [↓reduceIte]
        omega
      simp [heq,hbefore]
    obtain ⟨zs,u,hs,hn⟩ := ih ht hu'
    exact ⟨y :: zs,u,by simp [run,hb',hs],hn⟩

theorem demand_replace {η : InitialConfig d} {τ τ' : Stacks d}
    {x : Site d} {n : ℕ} (he : ∀ i ≠ (x,n), τ' i = τ i) :
    (η,τ) ∈ demand x n ↔ (η,τ') ∈ demand x n := by
  suffices H : ∀ σ σ' : Stacks d, (∀ i ≠ (x,n), σ' i = σ i) →
      (η,σ) ∈ demand x n → (η,σ') ∈ demand x n from
    ⟨H _ _ he, H _ _ (fun i h => (he i h).symm)⟩
  rintro σ σ' hs ⟨xs,hxs,hr⟩
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hr
  have hu : n < t.used x := by rw [run_initial_used ht]; exact hxs
  obtain ⟨ys,u,hs',hu'⟩ := replay_until ht (Nat.zero_le _) hu hs
  rw [run_initial_used hs'] at hu'
  exact ⟨ys,hu',Option.isSome_iff_exists.mpr ⟨u,hs'⟩⟩

noncomputable section
open Classical

def upto (x : Site d) : ℕ → Sample d → ℕ
  | 0, _ => 0
  | n+1, w => if w ∈ demand x n then n+1 else upto x n w

theorem upto_measurable (x : Site d) (n : ℕ) : Measurable (upto x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact Measurable.ite (measurable_demand x n) measurable_const ih

theorem upto_le (x : Site d) (n : ℕ) (w : Sample d) : upto x n w ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [upto]; split <;> omega

theorem upto_of_demand {x : Site d} {n : ℕ} {w : Sample d}
    (hw : w ∈ demand x n) : upto x n w = n := by
  cases n with
  | zero => rfl
  | succ n => rw [upto, ite_eq_left (demand_mono (Nat.le_succ _) hw)]

theorem upto_eq {w : Sample d} {v : Site d → ℕ} {c : Site d → Cell}
    (ht : ExactTerminal w.2 w.1 v c)
    (ha : ∀ y, ∃ s, Reachable Set.univ w.2 w.1 s ∧ s.used y = v y)
    (x : Site d) (n : ℕ) : upto x n w = min (v x) n := by
  induction n with
  | zero => simp [upto]
  | succ n ih =>
    rw [upto]
    split
    · rename_i hw
      obtain ⟨xs,hx,hr⟩ := hw
      obtain ⟨t,ht'⟩ := Option.isSome_iff_exists.mp hr
      have hv := run_count_le_budget (v := v) (fun y _ => ⟨_,le_rfl,_,ht y⟩) ht' x
      omega
    · rename_i hw
      obtain ⟨s,⟨xs,hr⟩,hs⟩ := ha x
      rw [run_initial_used hr] at hs
      have h : ¬ n < xs.count x :=
        fun hn => hw ⟨xs,hn,Option.isSome_iff_exists.mpr ⟨s,hr⟩⟩
      omega

end
end PC005215.SmoothFlux
end

-- Eventual
section
namespace PC005215

variable {d : ℕ} {η : InitialConfig d} {τ : Stacks d} {v : Site d → ℕ}
    {c : Site d → Cell} {W : Set (Site d)} {l : List (Site d)} {s : State d} {x : Site d}

theorem ExactTerminal.budget (ht : ExactTerminal τ η v c) :
    IsBudget Set.univ τ η v :=
  fun y _ => ⟨_, le_rfl, c y, ht y⟩

/-- Every stabilizing run containing the chosen legal prefix sites uses
at least that prefix's instruction count at each site. -/
theorem reachable_lower {r : State d} (hr : Reachable Set.univ τ η r) :
    ∃ V : Finset (Site d), ∀ W : Set (Site d), (V : Set (Site d)) ⊆ W →
      ∀ (l : List (Site d)) (s : State d), run W τ l (initialState η) = some s →
        (∀ y ∈ W, ¬ (s.cells y).ready) → r.used ≤ s.used := by
  obtain ⟨L, hL⟩ := hr
  refine ⟨L.toFinset, ?_⟩
  intro W hW l s hs hstable y
  obtain ⟨u, hu, _⟩ := replay_initial hL
    (fun _ hy => hW (List.mem_toFinset.mpr hy)) (fun _ _ => le_rfl)
  rw [run_initial_used hL]
  exact run_count_le_budget ((run_consistent hs).isBudget hstable) hu y

theorem UnboundedAt.eventual (h : UnboundedAt Set.univ τ η x) (k : ℕ) :
    ∃ V : Finset (Site d), ∀ W : Set (Site d), (V : Set (Site d)) ⊆ W →
      ∀ (l : List (Site d)) (s : State d), run W τ l (initialState η) = some s →
        (∀ y ∈ W, ¬ (s.cells y).ready) → k ≤ s.used x := by
  obtain ⟨r, hr, hk⟩ := h k
  obtain ⟨V, hV⟩ := reachable_lower hr
  exact ⟨V, fun W hW l s hs ht => hk.trans (hV W hW l s hs ht x)⟩

theorem ExactTerminal.eventual (ht : ExactTerminal τ η v c)
    (ha : ∀ y, ∃ r, Reachable Set.univ τ η r ∧ r.used y = v y) (x : Site d) :
    ∃ V : Finset (Site d), x ∈ V ∧
      ∀ W : Set (Site d), (V : Set (Site d)) ⊆ W →
        ∀ (l : List (Site d)) (s : State d), run W τ l (initialState η) = some s →
          (∀ y ∈ W, ¬ (s.cells y).ready) → s.used x = v x ∧ s.cells x = c x := by
  have hm (y : Site d) :
      ∃ V : Finset (Site d), ∀ W : Set (Site d), (V : Set (Site d)) ⊆ W →
        ∀ (l : List (Site d)) (s : State d), run W τ l (initialState η) = some s →
          (∀ z ∈ W, ¬ (s.cells z).ready) → s.used y = v y := by
    obtain ⟨r, hr, he⟩ := ha y
    obtain ⟨V, hV⟩ := reachable_lower hr
    refine ⟨V, ?_⟩
    intro W hW l s hs hstable
    apply le_antisymm
    · rw [run_initial_used hs]
      exact run_count_le_budget (ht.budget.mono (Set.subset_univ W) le_rfl) hs y
    · rw [← he]
      exact hV W hW l s hs hstable y
  choose A hA using hm
  let S := insert x (Finset.univ.image (source x))
  let V := insert x (S.biUnion A)
  have hx : x ∈ V := Finset.mem_insert_self _ _
  refine ⟨V, hx, ?_⟩
  intro W hW l s hs hstable
  have hv (y : Site d) (hy : y ∈ S) : s.used y = v y := by
    apply hA y W _ l s hs hstable
    intro z hz
    exact hW (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩))
  have hx' := hv x (Finset.mem_insert_self _ _)
  have hi : incoming τ s.used x = incoming τ v x := by
    apply Finset.sum_congr rfl
    intro e _
    rw [hv (source x e) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
  have hlocal := run_consistent hs x (hW hx)
  rw [hx', hi, (ht x).1] at hlocal
  exact ⟨hx', (Option.some.inj hlocal).symm⟩

theorem ExactTerminal.unique {w : Site d → ℕ} {c' : Site d → Cell}
    (ht : ExactTerminal τ η v c) (ht' : ExactTerminal τ η w c')
    (ha : ∀ y, ∃ r, Reachable Set.univ τ η r ∧ r.used y = v y)
    (ha' : ∀ y, ∃ r, Reachable Set.univ τ η r ∧ r.used y = w y) :
    v = w ∧ c = c' := by
  have he : v = w := by
    ext y
    obtain ⟨r, ⟨l, hl⟩, hy⟩ := ha y
    obtain ⟨r', ⟨l', hl'⟩, hy'⟩ := ha' y
    apply le_antisymm
    · rw [← hy, run_initial_used hl]
      exact run_count_le_budget ht'.budget hl y
    · rw [← hy', run_initial_used hl']
      exact run_count_le_budget ht.budget hl' y
  subst w
  exact ⟨rfl, funext (fun y => Option.some.inj ((ht y).1.symm.trans (ht' y).1))⟩

end PC005215
end

-- Cap
section
open MeasureTheory
namespace PC005215.SmoothFlux

noncomputable section

variable {d : ℕ}

/-- Natural-valued count. The supremum convention assigns zero on unbounded rows. -/
def cap (w : Sample d) (x : Site d) : ℕ := ⨆ n : ℕ, upto x n w

theorem cap_measurable (x : Site d) : Measurable (fun w => cap w x) :=
  Measurable.iSup (upto_measurable x)

theorem cap_eq {w : Sample d} {v : Site d → ℕ} {c : Site d → Cell}
    (ht : ExactTerminal w.2 w.1 v c)
    (ha : ∀ y, ∃ s, Reachable Set.univ w.2 w.1 s ∧ s.used y = v y) :
    cap w = v := by
  ext x
  have h (n : ℕ) : upto x n w ≤ v x := by
    rw [upto_eq ht ha]
    exact min_le_left _ _
  apply le_antisymm (ciSup_le h)
  have hb : BddAbove (Set.range fun n => upto x n w) := ⟨v x,Set.forall_mem_range.mpr h⟩
  have he := le_ciSup hb (v x)
  rwa [upto_eq ht ha, min_self] at he

theorem jump_measurable (x : Site d) (e : Direction d) :
    Measurable (fun t : Stacks d × ℕ => jumpCount t.1 x e t.2) := by
  apply measurable_from_prod_countable_left
  intro n
  unfold jumpCount
  refine Finset.measurable_fun_sum (f := fun j (τ : Stacks d) =>
    if τ (x,j) = some e then 1 else 0) (Finset.range n) ?_
  intro j _
  apply Measurable.ite _ measurable_const measurable_const
  have h : Measurable (fun τ : Stacks d => τ (x,j)) := measurable_pi_apply _
  exact h (measurableSet_singleton (some e))

theorem flow_measurable (x : Site d) (e : Direction d) :
    Measurable (fun w : Sample d => prefixFlow w.2 (cap w) x e) :=
  (jump_measurable x e).comp (measurable_snd.prodMk (cap_measurable x))

def bit (w : Sample d) (x : Site d) : ℝ :=
  min 1 ((w.1 x + incoming w.2 (cap w) x - ∑ e, prefixFlow w.2 (cap w) x e : ℕ) : ℝ)

theorem bit_nonneg (w : Sample d) (x : Site d) : 0 ≤ bit w x :=
  le_min zero_le_one (Nat.cast_nonneg _)

theorem bit_le (w : Sample d) (x : Site d) : bit w x ≤ 1 :=
  min_le_left _ _

theorem bit_measurable (x : Site d) : Measurable (fun w => bit w x) := by
  have hi : Measurable (fun w : Sample d => incoming w.2 (cap w) x) :=
    Finset.measurable_fun_sum _ (fun e _ => flow_measurable (source x e) e)
  have ho : Measurable (fun w : Sample d => ∑ e, prefixFlow w.2 (cap w) x e) :=
    Finset.measurable_fun_sum _ (fun e _ => flow_measurable x e)
  have hη : Measurable (fun w : Sample d => w.1 x) :=
    (measurable_pi_apply x).comp measurable_fst
  have hm : Measurable (fun w : Sample d =>
      w.1 x + incoming w.2 (cap w) x - ∑ e, prefixFlow w.2 (cap w) x e) :=
    (hη.add hi).sub ho
  exact measurable_const.min (measurable_of_countable (f := Nat.cast (R := ℝ)) |>.comp hm)

theorem bit_eq {w : Sample d} {c : Site d → Cell}
    (ht : ExactTerminal w.2 w.1 (cap w) c) (x : Site d) : bit w x = (c x).mass := by
  have h : w.1 x + incoming w.2 (cap w) x =
      (c x).mass + ∑ e, prefixFlow w.2 (cap w) x e := ht.capacity x
  rw [bit,h,Nat.add_sub_cancel,min_eq_right]
  exact_mod_cast Cell.mass_le_one (ht x).2

theorem exact_cap (hd : 0 < d) {w : Sample d} (hf : Fair w.2) (hn : w ∉ activityEvent d) :
    ∃ c, ExactTerminal w.2 w.1 (cap w) c ∧
      (∀ y, ∃ s, Reachable Set.univ w.2 w.1 s ∧ s.used y = cap w y) ∧
      ∀ x, bit w x = (c x).mass := by
  obtain ⟨v,c,ht,_,ha⟩ := hf.exists_exact hd hn
  have he := cap_eq (w := w) ht ha
  subst v
  exact ⟨c,ht,ha,bit_eq (w := w) ht⟩

end
end PC005215.SmoothFlux
end

-- SettledLimit
section
open MeasureTheory Filter Topology
open scoped NNReal

namespace PC005215.Harmonic

open PC005215.Finite PC005215.Finite.Wired PC005215.SmoothFlux

noncomputable section

variable {d : ℕ}

/-- Mass at a site after wired stabilization. The value is zero if the tape never stops. -/
def finiteBit (V : Finset (Site d)) (x : Site d) (w : Sample d) : ℝ :=
  ∑ S : Finset ↥V, (event ∅ (activeOn V w.1) S).indicator (fun _ => ((bed S x).mass : ℝ)) w.2

theorem finiteBit_eq (x : Site d) {V : Finset (Site d)} {w : Sample d} {S : Finset ↥V}
    (h : w.2 ∈ event ∅ (activeOn V w.1) S) : finiteBit V x w = (bed S x).mass := by
  unfold finiteBit
  rw [Finset.sum_eq_single S]
  · exact Set.indicator_of_mem h _
  · intro R _ hR
    exact Set.indicator_of_notMem
      (fun hr => Set.disjoint_left.mp (event_disjoint ∅ _ hR) hr h) _
  · simp

theorem finiteBit_bound (V : Finset (Site d)) (x : Site d) (w : Sample d) :
    ‖finiteBit V x w‖ ≤ 1 := by
  by_cases h : ∃ S : Finset ↥V, w.2 ∈ event ∅ (activeOn V w.1) S
  · obtain ⟨S,hS⟩ := h
    rw [finiteBit_eq x hS]
    unfold bed
    split_ifs <;> simp [Cell.mass]
  · have he : finiteBit V x w = 0 :=
      Finset.sum_eq_zero fun S _ => Set.indicator_of_notMem (fun hh => h ⟨S,hh⟩) _
    simp [he]

theorem measurable_finiteBit (V : Finset (Site d)) (x : Site d) : Measurable (finiteBit V x) := by
  let C (l : ↥V → ℕ) := fun y : Site d => if h : y ∈ V then Cell.active (l ⟨y,h⟩) else .active 0
  let H (z : Stacks d × (↥V → ℕ)) :=
    ∑ S : Finset ↥V, (event ∅ (C z.2) S).indicator (fun _ => ((bed S x).mass : ℝ)) z.1
  have hH : Measurable H := by
    apply measurable_from_prod_countable_left
    intro l
    refine Finset.measurable_fun_sum (f := fun S : Finset ↥V =>
      (event ∅ (C l) S).indicator (fun _ => ((bed S x).mass : ℝ))) Finset.univ ?_
    intro S _
    exact measurable_const.indicator (event_measurable ∅ S (C l))
  have hr : Measurable (fun w : Sample d => fun i : ↥V => w.1 i.val) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_fst
  have he (w : Sample d) : activeOn V w.1 = C (fun i => w.1 i.val) := by
    funext y
    by_cases h : y ∈ V <;> simp [C,activeOn,restrictInput,initialState,h]
  have hEq : finiteBit V x = H ∘ (fun w : Sample d => (w.2,fun i : ↥V => w.1 i.val)) := by
    funext w
    unfold finiteBit
    rw [he w]
    rfl
  rw [hEq]
  exact hH.comp (measurable_snd.prodMk hr)

variable (hd : 0 < d) (r : ℝ≥0) (ν : ProbabilityMeasure (InitialConfig d))

theorem integral_finiteBit_stack (V : Finset (Site d)) (x : Site d) (η : InitialConfig d) :
    (∫ τ, finiteBit V x (η,τ) ∂stackLaw hd r) = settled hd r V x η := by
  simp only [finiteBit]
  rw [integral_finsetSum]
  · unfold settled extend
    split
    · rename_i hx
      simp only [occupancy_def]
      apply Finset.sum_congr rfl
      intro S _
      rw [integral_indicator (event_measurable ∅ S (activeOn V η)), setIntegral_const,
        smul_eq_mul, mul_comm]
      by_cases h : (⟨x,hx⟩ : ↥V) ∈ S <;> simp [bed,hx,h,Cell.mass,Wired.dist]
    · rename_i hx
      simp [bed,hx,Cell.mass]
  · intro S _
    exact (integrable_const ((bed S x).mass : ℝ)).indicator (event_measurable ∅ S (activeOn V η))

theorem meanSettled_eq (V : Finset (Site d)) (x : Site d) :
    meanSettled hd r ν V x = ∫ w, finiteBit V x w ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r)) := by
  rw [integral_prod _ (Integrable.of_bound (measurable_finiteBit V x).aestronglyMeasurable
    1 (Eventually.of_forall (finiteBit_bound V x)))]
  simp_rw [integral_finiteBit_stack]
  rfl

/-- Restricting the input outside the domain preserves every cell of the terminal state inside. -/
theorem finiteBit_of_stable {V : Finset (Site d)} {w : Sample d} {x : Site d}
    {l : List (Site d)} {s : State d} (hx : x ∈ V)
    (hs : run V w.2 l (initialState w.1) = some s)
    (hstable : ∀ y ∈ V, ¬ (s.cells y).ready) : finiteBit V x w = (s.cells x).mass := by
  have he (y : Site d) (hy : y ∈ V) : w.1 y = restrictInput V w.1 y := by
    simp [restrictInput,hy]
  have hm := mem_domain_of_run hs
  obtain ⟨t,ht,hu⟩ := replay_initial (ξ := restrictInput V w.1) hs hm
    (fun y hy => (he y (hm y hy)).le)
  have hc (y : Site d) (hy : y ∈ V) : t.cells y = s.cells y := by
    have hy' := run_consistent hs y hy
    rw [he y hy, hu, run_consistent ht y hy] at hy'
    exact Option.some.inj hy'
  have hstop : ∀ y ∈ V, ¬ (t.cells y).ready := by
    intro y hy
    rw [hc y hy]
    exact hstable y hy
  have hout : ∀ y ∉ V, t.cells y = .active 0 := by
    intro y hy
    rw [outside ht hy]
    simp [initialState,restrictInput,hy]
  obtain ⟨U,hU⟩ := stable_is_bed hstop hout
  have hEvt : w.2 ∈ event ∅ (activeOn V w.1) U := ⟨l,t,ht,hstop,hU,by simp,by simp⟩
  rw [finiteBit_eq x hEvt, ← hU, hc x hx]

theorem finiteBit_eventual (hd : 0 < d) {w : Sample d} (hf : Fair w.2) (hn : w ∉ activityEvent d)
    (x : Site d) : ∀ᶠ V in atTop, finiteBit V x w = bit w x := by
  obtain ⟨c,ht,ha,hbit⟩ := exact_cap hd hf hn
  obtain ⟨A,hx,hA⟩ := ht.eventual ha x
  filter_upwards [eventually_ge_atTop A] with V hV
  obtain ⟨l,s,hs,hstop⟩ := hf.exists_stabilizing hd V w.1
  have he := (hA V hV l s hs hstop).2
  rw [finiteBit_of_stable (w := w) (hV hx) hs hstop, he, hbit]

theorem meanSettled_tendsto (hn : activityProbability hd r ν = 0) :
    Tendsto (fun V => meanSettled hd r ν V 0) atTop
      (𝓝 (∫ w, bit w 0 ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r)))) := by
  simp_rw [meanSettled_eq]
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun V => (measurable_finiteBit V 0).aestronglyMeasurable)
    ⟨1,Eventually.of_forall fun V => Eventually.of_forall (finiteBit_bound V 0)⟩ ?_
  have hinact : ∀ᵐ w ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r)), w ∉ activityEvent d := by
    rw [ae_iff]
    simpa [activityProbability] using hn
  have hfair : ∀ᵐ w ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r)), Fair w.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (ν : Measure (InitialConfig d)))).ae (ae_fair hd r)
  filter_upwards [hinact,hfair] with w hw hf
  exact tendsto_const_nhds.congr' ((finiteBit_eventual hd hf hw 0).mono fun _ he => he.symm)

end
end PC005215.Harmonic
end

-- ShiftMean
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic

open PC005215.SmoothFlux

variable {d : ℕ}

/-- The same legal stabilizing list computes both finite-volume observables after translation. -/
theorem finiteBit_shift (hd : 0 < d) {w : Sample d} (hf : Fair w.2)
    {U V : Finset (Site d)} (a x : Site d) (hx : x ∈ U)
    (h : ∀ y, y ∈ U ↔ y+a ∈ V) :
    finiteBit U x (shiftSample a w) = finiteBit V (x+a) w := by
  obtain ⟨xs,s,hr,hst⟩ := hf.exists_stabilizing hd V w.1
  have he : ((xs.map (fun y => y-a)).map (fun y => y+a)) = xs := by
    simp [List.map_map, Function.comp_def]
  have hr' : run U (shiftSample a w).2 (xs.map (fun y => y-a))
      (initialState (shiftSample a w).1) = some (shiftState a s) := by
    rw [shiftSample_snd,shiftSample_fst,run_shift_initial a (D := ↑U) (E := ↑V) h,he,hr]
    rfl
  have hst' (y) (hy : y ∈ U) : ¬ ((shiftState a s).cells y).ready :=
    hst (y+a) ((h y).mp hy)
  rw [finiteBit_of_stable (w := shiftSample a w) hx hr' hst',
    finiteBit_of_stable (w := w) ((h x).mp hx) hr hst]
  rfl

theorem meanSettled_shift (hd : 0 < d) (r : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d)) (hν : IsErgodicInitialLaw ν)
    (V : Finset (Site d)) (x : Site d) (hx : x ∈ V) :
    meanSettled hd r ν V x = meanSettled hd r ν (V.image (fun y => y-x)) 0 := by
  let U := V.image (fun y => y-x)
  let μ := (ν : Measure (InitialConfig d)).prod (stackLaw hd r)
  have hU : (0 : Site d) ∈ U := (mem_sub_image V x 0).mpr (by simpa)
  have hfair : ∀ᵐ w ∂μ, Fair w.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (ν : Measure (InitialConfig d)))).ae (ae_fair hd r)
  have hp := shiftSample_preserving hd r hν x
  rw [meanSettled_eq hd r ν V x,meanSettled_eq hd r ν U 0]
  calc
    _ = ∫ w, finiteBit U 0 (shiftSample x w) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfair] with w hw
      simpa only [zero_add] using (finiteBit_shift hd (w := w) hw (V := V)
        x 0 hU (mem_sub_image V x)).symm
    _ = ∫ w, finiteBit U 0 w ∂μ.map (shiftSample x) :=
      (integral_map hp.measurable.aemeasurable
        (measurable_finiteBit U 0).aestronglyMeasurable).symm
    _ = _ := by rw [show μ.map (shiftSample x) = μ from hp.map_eq]

end PC005215.Harmonic
end

-- HarmonicUpper
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic

variable {d : ℕ}

/-- The expected mass at a fixed site cannot exceed the initial density.
Averaging over the box controls mass lost at its boundary. -/
theorem bit_le_density (hd : 0 < d) (r : ℝ≥0) (ν : ProbabilityMeasure (InitialConfig d))
    (hν : IsErgodicInitialLaw ν) (hf : activityProbability hd r ν = 0) :
    (∫ w, SmoothFlux.bit w 0 ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r))) ≤ density ν :=
  meanSettled_limit_le hd r ν hν (meanSettled_shift hd r ν hν)
    (meanSettled_tendsto hd r ν hf)

end PC005215.Harmonic
end

-- MarkedCylinder
section
open MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ENNReal symmDiff

namespace PC005215.Marked

variable {α β ι κ : Type} [MeasurableSpace α] [MeasurableSpace β]

/-- The base may be observed in full. Only finitely many mark coordinates are inspected. -/
def localSets (α β κ : Type) [MeasurableSpace α] [MeasurableSpace β] :
    Set (Set (α × (κ → β))) :=
  {B | MeasurableSet B ∧ ∃ s : Finset κ, ∀ x : α, ∀ τ σ : κ → β,
    (∀ i ∈ s, τ i = σ i) → ((x,τ) ∈ B ↔ (x,σ) ∈ B)}

theorem local_ring : IsSetRing (localSets α β κ) := by
  classical
  constructor
  · exact ⟨MeasurableSet.empty, ∅, fun _ _ _ _ => Iff.rfl⟩
  · rintro s t ⟨hs,S,hS⟩ ⟨ht,T,hT⟩
    refine ⟨hs.union ht,S ∪ T,?_⟩
    intro x τ σ h
    exact or_congr (hS x τ σ (fun i hi => h i (Finset.mem_union_left _ hi)))
      (hT x τ σ (fun i hi => h i (Finset.mem_union_right _ hi)))
  · rintro s t ⟨hs,S,hS⟩ ⟨ht,T,hT⟩
    refine ⟨hs.diff ht,S ∪ T,?_⟩
    intro x τ σ h
    exact and_congr (hS x τ σ (fun i hi => h i (Finset.mem_union_left _ hi)))
      (not_congr (hT x τ σ (fun i hi => h i (Finset.mem_union_right _ hi))))

theorem local_generate :
    (inferInstance : MeasurableSpace (α × (κ → β))) = generateFrom (localSets α β κ) := by
  refine le_antisymm ?_ (generateFrom_le (fun _ h => h.1))
  have h₁ : @Measurable (α × (κ → β)) α (generateFrom (localSets α β κ)) _ Prod.fst := by
    intro B hB
    exact measurableSet_generateFrom ⟨measurable_fst hB,∅,fun _ _ _ _ => Iff.rfl⟩
  have h₂ : @Measurable (α × (κ → β)) (κ → β) (generateFrom (localSets α β κ)) _
      Prod.snd := by
    refine @Measurable.of_eval (α × (κ → β)) κ (fun _ => β) (generateFrom (localSets α β κ)) _ Prod.snd ?_
    intro i B hB
    refine measurableSet_generateFrom ⟨((measurable_pi_apply i).comp measurable_snd) hB,
      {i},?_⟩
    intro x τ σ e
    change τ i ∈ B ↔ σ i ∈ B
    rw [e i (Finset.mem_singleton_self _)]
  exact fun _ h => (h₁.prodMk h₂) h

theorem approximate {μ : Measure (α × (κ → β))} [IsFiniteMeasure μ]
    {A : Set (α × (κ → β))} (ha : MeasurableSet A) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ B ∈ localSets α β κ, μ (B ∆ A) < ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetRing local_ring _ local_generate ha he
  refine ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr ?_,by simp⟩
  exact ⟨MeasurableSet.univ,∅,fun _ _ _ _ => Iff.rfl⟩

variable (ν : Measure β) [IsProbabilityMeasure ν]

theorem preserving {f : κ → κ} (hf : Function.Injective f) :
    MeasurePreserving (fun (τ : κ → β) i => τ (f i))
      (Measure.infinitePi fun _ : κ => ν) (Measure.infinitePi fun _ : κ => ν) :=
  ⟨Measurable.of_eval fun i => measurable_pi_apply (f i),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ => ν) hf⟩

theorem factor [Nonempty β] {B : Set (κ → β)} (hB : MeasurableSet B) {s : Set κ}
    (h : ∀ τ σ : κ → β, (∀ i ∈ s, τ i = σ i) → (τ ∈ B ↔ σ ∈ B)) :
    ∃ C : Set (s → β), MeasurableSet C ∧ (fun τ : κ → β => fun i : s => τ i.val) ⁻¹' C = B := by
  classical
  obtain ⟨b⟩ := (inferInstance : Nonempty β)
  let f : (s → β) → (κ → β) := fun τ i => if hi : i ∈ s then τ ⟨i,hi⟩ else b
  have hm : Measurable f := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ s
    · simpa [f,hi] using (measurable_pi_apply (⟨i,hi⟩ : s) : Measurable (fun τ : s → β => τ ⟨i,hi⟩))
    · simp [f,hi]
  refine ⟨f ⁻¹' B, hB.preimage hm, ?_⟩
  ext τ
  exact h _ τ (fun i hi => by simp [f,hi])

theorem separate_inter {B : Set (α × (κ → β))} (hB : MeasurableSet B)
    {s : Finset κ} (h : ∀ x : α, ∀ τ σ : κ → β,
      (∀ i ∈ s, τ i = σ i) → ((x,τ) ∈ B ↔ (x,σ) ∈ B))
    {f : κ → κ} (hf : ∀ i ∈ s, f i ∉ s) (x y : α) :
    let ρ := Measure.infinitePi fun _ : κ => ν
    let b := Prod.mk x ⁻¹' B
    let c := (fun τ : κ → β => (y, fun i => τ (f i))) ⁻¹' B
    ρ (b ∩ cᶜ) = ρ b * ρ cᶜ := by
  classical
  let ρ := Measure.infinitePi fun _ : κ => ν
  let b := Prod.mk x ⁻¹' B
  let c := (fun τ : κ → β => (y, fun i => τ (f i))) ⁻¹' B
  have hi : iIndepFun (fun i (τ : κ → β) => τ i) ρ :=
    iIndepFun_infinitePi (P := fun _ => ν) (X := fun _ z => z) (fun _ => measurable_id)
  have hd : Disjoint (s : Set κ) (s : Set κ)ᶜ := disjoint_compl_right
  have hind := hi.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  have hb : MeasurableSet b := hB.preimage (measurable_const.prodMk measurable_id)
  have hc : MeasurableSet c := hB.preimage
    (measurable_const.prodMk (Measurable.of_eval fun i => measurable_pi_apply (f i)))
  let : Nonempty β := nonempty_of_isProbabilityMeasure ν
  obtain ⟨u,hu,he⟩ := factor hb (s := (s : Set κ)) (h x)
  obtain ⟨v,hv,hv'⟩ := factor hc.compl (s := (s : Set κ)ᶜ)
    (fun τ σ e => not_congr (h y (fun i => τ (f i)) (fun i => σ (f i)) (fun i h => e _ (hf i h))))
  change ρ (b ∩ cᶜ) = ρ b * ρ cᶜ
  rw [← he,← hv']
  exact hind.measure_inter_preimage_eq_mul _ _ hu hv

end PC005215.Marked
end

-- MarkedSection
section
open MeasureTheory MeasurableSpace ProbabilityTheory
open scoped ENNReal symmDiff

namespace PC005215.Marked

variable {α β ι κ : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem section_bound (ρ : Measure β) [IsProbabilityMeasure ρ] (a b c : Set β)
    (h : ρ (b ∩ cᶜ) = ρ b * ρ cᶜ) :
    ρ a * ρ aᶜ ≤ ((ρ (b ∆ a) + ρ (c ∆ a)) + ρ (c ∆ a)) + ρ (b ∆ a) := by
  have ha : ρ a ≤ ρ b + ρ (b ∆ a) := by
    apply le_trans _ (measure_union_le _ _)
    exact measure_mono (by grind)
  have hc : ρ aᶜ ≤ ρ cᶜ + ρ (c ∆ a) := by
    apply le_trans _ (measure_union_le _ _)
    exact measure_mono (by grind)
  have hbc : ρ b * ρ cᶜ ≤ ρ (b ∆ a) + ρ (c ∆ a) := by
    rw [← h]
    apply le_trans _ (measure_union_le _ _)
    exact measure_mono (by grind)
  calc
    _ ≤ (ρ b + ρ (b ∆ a)) * ρ aᶜ := mul_le_mul_left ha _
    _ = ρ b * ρ aᶜ + ρ (b ∆ a) * ρ aᶜ := add_mul _ _ _
    _ ≤ ρ b * (ρ cᶜ + ρ (c ∆ a)) + ρ (b ∆ a) :=
      add_le_add (mul_le_mul_right hc _) (mul_le_of_le_one_right' prob_le_one)
    _ = (ρ b * ρ cᶜ + ρ b * ρ (c ∆ a)) + ρ (b ∆ a) := by rw [mul_add]
    _ ≤ _ := add_le_add_left (add_le_add hbc (mul_le_of_le_one_left' prob_le_one)) _

theorem integral_bound (μ : Measure α) (ρ : Measure β) [IsProbabilityMeasure ρ]
    {A B C : Set (α × β)} (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (h : ∀ x, ρ ((Prod.mk x ⁻¹' B) ∩ (Prod.mk x ⁻¹' C)ᶜ) =
      ρ (Prod.mk x ⁻¹' B) * ρ (Prod.mk x ⁻¹' C)ᶜ) :
    (∫⁻ x, ρ (Prod.mk x ⁻¹' A) * ρ (Prod.mk x ⁻¹' Aᶜ) ∂μ) ≤
      ((μ.prod ρ (B ∆ A) + μ.prod ρ (C ∆ A)) + μ.prod ρ (C ∆ A)) + μ.prod ρ (B ∆ A) := by
  have h1 := hb.symmDiff ha
  have h2 := hc.symmDiff ha
  have hm1 := measurable_measure_prodMk_left (ν := ρ) h1
  have hm2 := measurable_measure_prodMk_left (ν := ρ) h2
  rw [Measure.prod_apply h1,Measure.prod_apply h2,← lintegral_add_right _ hm2,
    ← lintegral_add_right _ hm2,← lintegral_add_right _ hm1]
  apply lintegral_mono
  intro x
  simp only [Set.preimage_symmDiff, Set.preimage_compl]
  exact section_bound ρ _ _ _ (h x)

variable (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (g : ι → α → α) (h : ι → κ → κ)

theorem section_dichotomy (hg : ∀ a, MeasurePreserving (g a) μ μ)
    (hh : ∀ a, Function.Injective (h a))
    (hsep : ∀ s : Finset κ, ∃ a, ∀ i ∈ s, h a i ∉ s)
    (A : Set (α × (κ → β))) (ha : MeasurableSet A)
    (hinv : ∀ a, Prod.map (g a) (fun τ i => τ (h a i)) ⁻¹' A
      =ᵐ[μ.prod (Measure.infinitePi fun _ : κ => ν)] A) :
    let ρ := Measure.infinitePi fun _ : κ => ν
    ∀ᵐ x ∂μ, ρ (Prod.mk x ⁻¹' A) = 0 ∨ ρ (Prod.mk x ⁻¹' Aᶜ) = 0 := by
  let ρ := Measure.infinitePi fun _ : κ => ν
  let m := μ.prod ρ
  let p := fun x => ρ (Prod.mk x ⁻¹' A) * ρ (Prod.mk x ⁻¹' Aᶜ)
  have hp : Measurable p := (measurable_measure_prodMk_left ha).mul
    (measurable_measure_prodMk_left ha.compl)
  have hzero : (∫⁻ x, p x ∂μ) = 0 := by
    by_contra hn
    obtain ⟨B,⟨hb,s,hs⟩,he⟩ := approximate (μ := m) ha
      (ENNReal.half_pos (ENNReal.half_pos hn).ne')
    obtain ⟨a,hf⟩ := hsep s
    let L := Prod.map (g a) (fun τ : κ → β => fun i => τ (h a i))
    have hL : MeasurePreserving L m m := (hg a).prod (preserving ν (hh a))
    let C := L ⁻¹' B
    have hc : MeasurableSet C := hb.preimage hL.measurable
    have hbound := integral_bound μ ρ ha hb hc (fun x => separate_inter ν hb hs hf x (g a x))
    have he' : m (C ∆ A) ≤ m (B ∆ A) := by
      apply (measure_symmDiff_le C (L ⁻¹' A) A).trans
      have hnull : m ((L ⁻¹' A) ∆ A) = 0 := measure_symmDiff_eq_zero_iff.mpr (hinv a)
      rw [hnull,add_zero]
      unfold C
      rw [← Set.preimage_symmDiff,hL.measure_preimage (hb.symmDiff ha).nullMeasurableSet]
    have he'' := lt_of_le_of_lt he' he
    have hp2 := (ENNReal.add_lt_add he he'').trans_eq (ENNReal.add_halves _)
    have hp3 := (ENNReal.add_lt_add he'' he).trans_eq (ENNReal.add_halves _)
    have hlt := (ENNReal.add_lt_add hp2 hp3).trans_eq (ENNReal.add_halves _)
    rw [add_assoc] at hbound
    exact hlt.not_ge hbound
  filter_upwards [(lintegral_eq_zero_iff hp).mp hzero] with x hx
  exact mul_eq_zero.mp hx

end PC005215.Marked
end

-- ErgodicStack
section
open MeasureTheory
open scoped NNReal

namespace PC005215

namespace Marked

variable {α β ι κ : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (g : ι → α → α) (h : ι → κ → κ)

/-- Ergodicity persists after adjoining independent identically distributed marks when
each finite set of mark indices can be moved off itself by one of the given maps. -/
theorem ergodic_prod (hg : ∀ a, MeasurePreserving (g a) μ μ)
    (hh : ∀ a, Function.Injective (h a))
    (hsep : ∀ s : Finset κ, ∃ a, ∀ i ∈ s, h a i ∉ s)
    (herg : ∀ A, MeasurableSet A → (∀ a, g a ⁻¹' A =ᵐ[μ] A) → μ A = 0 ∨ μ A = 1)
    (A : Set (α × (κ → β))) (ha : MeasurableSet A)
    (hinv : ∀ a, Prod.map (g a) (fun τ i => τ (h a i)) ⁻¹' A
      =ᵐ[μ.prod (Measure.infinitePi fun _ : κ => ν)] A) :
    μ.prod (Measure.infinitePi fun _ : κ => ν) A = 0 ∨
      μ.prod (Measure.infinitePi fun _ : κ => ν) A = 1 := by
  let ρ := Measure.infinitePi fun _ : κ => ν
  let E := {x | ρ (Prod.mk x ⁻¹' A) = 0}
  have he : MeasurableSet E :=
    (measurable_measure_prodMk_left (ν := ρ) ha) (measurableSet_singleton 0)
  have hi : ∀ a, g a ⁻¹' E =ᵐ[μ] E := by
    intro a
    filter_upwards [Measure.ae_ae_of_ae_prod (hinv a)] with x hx
    have heq : ρ (Prod.mk (g a x) ⁻¹' A) = ρ (Prod.mk x ⁻¹' A) := by
      have hm : MeasurableSet (Prod.mk (g a x) ⁻¹' A) :=
        ha.preimage (measurable_const.prodMk measurable_id)
      rw [← (preserving ν (hh a)).measure_preimage hm.nullMeasurableSet]
      exact measure_congr hx
    change (ρ (Prod.mk (g a x) ⁻¹' A) = 0) = (ρ (Prod.mk x ⁻¹' A) = 0)
    rw [heq]
  rcases herg E he hi with hz | ho
  · right
    apply (prob_compl_eq_zero_iff ha).mp
    apply (Measure.measure_prod_null ha.compl).mpr
    have hn : ∀ᵐ x ∂μ, x ∉ E := compl_mem_ae_iff.mpr hz
    filter_upwards [section_dichotomy μ ν g h hg hh hsep A ha hinv, hn] with x hx hn'
    exact hx.resolve_left hn'
  · left
    apply (Measure.measure_prod_null ha).mpr
    exact mem_ae_iff.mpr ((prob_compl_eq_zero_iff he).mpr ho)

theorem site_separate {d : ℕ} (hd : 0 < d) (S : Finset (Site d)) :
    ∃ a, ∀ i ∈ S, i + a ∉ S := by
  classical
  let : Infinite (Site d) := Infinite.of_injective (fun n : ℤ => fun _ : Fin d => n)
    (fun _ _ he => congrFun he ⟨0,hd⟩)
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (S.biUnion fun x => S.image fun y => y - x)
  refine ⟨a, fun i hi hij => ha (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)⟩
  exact Finset.mem_image.mpr ⟨i+a, hij, by simp⟩

theorem stack_separate {d : ℕ} (hd : 0 < d) (S : Finset (Site d × ℕ)) :
    ∃ a, ∀ i ∈ S, (i.1 + a, i.2) ∉ S := by
  obtain ⟨a,ha⟩ := site_separate hd (S.image Prod.fst)
  exact ⟨a, fun i hi h => ha i.1 (Finset.mem_image_of_mem Prod.fst hi)
    (Finset.mem_image_of_mem Prod.fst h)⟩

end Marked

theorem shiftSample_ergodic {d : ℕ} (hd : 0 < d) (r : ℝ≥0)
    {ν : ProbabilityMeasure (InitialConfig d)} (h : IsErgodicInitialLaw ν)
    (A : Set (InitialConfig d × Stacks d)) (ha : MeasurableSet A)
    (hinv : ∀ a, shiftSample a ⁻¹' A =ᵐ[(ν : Measure _).prod (stackLaw hd r)] A) :
    (ν : Measure _).prod (stackLaw hd r) A = 0 ∨
      (ν : Measure _).prod (stackLaw hd r) A = 1 := by
  apply Marked.ergodic_prod (ν : Measure _) (instructionPMF hd r).toMeasure translate
    (fun a (i : Site d × ℕ) => (i.1+a,i.2)) h.1 _ (Marked.stack_separate hd) h.2.1 A ha hinv
  intro a i j hij
  simpa [Prod.ext_iff] using hij

end PC005215
end

-- ShiftDemand
section
namespace PC005215.SmoothFlux

variable {d : ℕ}

theorem demand_shift (a x : Site d) (n : ℕ) (w : Sample d) :
    shiftSample a w ∈ demand x n ↔ w ∈ demand (x+a) n :=
  exists_count_shift a x (D := Set.univ) (E := Set.univ)
    (fun _ => Iff.rfl) w (fun k => n < k)

end PC005215.SmoothFlux
end

-- CapShift
section
open MeasureTheory Filter
open scoped NNReal

namespace PC005215.SmoothFlux

noncomputable section

variable {d : ℕ}

theorem upto_shift (a x : Site d) (n : ℕ) (w : Sample d) :
    upto x n (shiftSample a w) = upto (x+a) n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [upto,upto,ih]
    by_cases h : w ∈ demand (x+a) n
    · rw [ite_eq_left ((demand_shift a x n w).mpr h),ite_eq_left h]
    rw [ite_eq_right (mt (demand_shift a x n w).mp h),ite_eq_right h]

theorem cap_shift (a x : Site d) (w : Sample d) :
    cap (shiftSample a w) x = cap w (x+a) := by
  simp only [cap,upto_shift]

theorem flow_shift (a x : Site d) (w : Sample d) (e : Direction d) :
    prefixFlow (shiftSample a w).2 (cap (shiftSample a w)) x e =
      prefixFlow w.2 (cap w) (x+a) e := by
  simp only [prefixFlow,jumpCount,cap_shift,shiftSample_snd,shiftStacks_apply]
  rfl

theorem bit_shift (a x : Site d) (w : Sample d) :
    bit (shiftSample a w) x = bit w (x+a) := by
  have he : incoming (shiftSample a w).2 (cap (shiftSample a w)) x =
      incoming w.2 (cap w) (x+a) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [show source (x+a) e = source x e + a from neighbor_shift _ _ _ _]
    exact flow_shift a (source x e) w e
  simp only [bit,he,flow_shift,shiftSample_fst,translate]

def flux (p : ℝ) (n : ℕ) (x : Site d) (e : Direction d) (w : Sample d) : ℝ :=
  Q p n (prefixFlow w.2 (cap w) x e)

theorem flux_measurable (p : ℝ) (n : ℕ) (x : Site d) (e : Direction d) :
    Measurable (flux p n x e) :=
  (measurable_of_countable (Q p n)).comp (flow_measurable x e)

theorem flux_integrable {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (x : Site d) (e : Direction d)
    (μ : Measure (Sample d)) [IsFiniteMeasure μ] : Integrable (flux p n x e) μ :=
  Integrable.of_bound (flux_measurable p n x e).aestronglyMeasurable _
    (.of_forall fun _ => Q_bound hp n _)

theorem flux_mean {μ : Measure (Sample d)}
    (h : ∀ a, MeasurePreserving (shiftSample a) μ μ)
    (p : ℝ) (n : ℕ) (x : Site d) (e : Direction d) :
    (∫ w, flux p n 0 e w ∂μ) = ∫ w, flux p n x e w ∂μ := by
  have he := integral_map (h x).measurable.aemeasurable
    (μ := μ) (flux_measurable p n 0 e).aestronglyMeasurable
  rw [(h x).map_eq] at he
  simpa only [flux,flow_shift,zero_add] using he

end
end PC005215.SmoothFlux
end

-- Vacancies
section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace PC005215
open SmoothFlux

variable {d : ℕ}

/-- A shift of a half-space is nested with the original half-space. Equal
probabilities thus give invariance modulo null sets. -/
theorem ae_in_halfspace (hd : 0 < d) (r : ℝ≥0) (ν : ProbabilityMeasure (InitialConfig d))
    (hν : IsErgodicInitialLaw ν)
    (hm : (∫ w, bit w 0 ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r))) < 1)
    (f : Site d → ℤ) (hf : ∀ x y, f (x+y) = f x + f y)
    (k : ℤ) (hk : ∃ x, k < f x) :
    ∀ᵐ w ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r)),
      ∃ x, k < f x ∧ bit w x ≠ 1 := by
  let μ := (ν : Measure (InitialConfig d)).prod (stackLaw hd r)
  let A : Set (InitialConfig d × Stacks d) := {w | ∃ x, k < f x ∧ bit w x ≠ 1}
  have ha : MeasurableSet A := by
    simp only [A, Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro x
    by_cases h : k < f x
    · simp only [h, true_and]
      exact (measurableSet_eq_fun (bit_measurable x) measurable_const).compl
    · simp [h]
  have hinv (a : Site d) : shiftSample a ⁻¹' A =ᵐ[μ] A := by
    have hp := shiftSample_preserving hd r hν a
    have he : μ (shiftSample a ⁻¹' A) = μ A := hp.measure_preimage ha.nullMeasurableSet
    rcases le_total 0 (f a) with h|h
    · refine ae_eq_of_subset_of_measure_ge ?_ he.ge
        (hp.measurable ha).nullMeasurableSet (measure_ne_top _ _)
      rintro w ⟨x,hx,hb⟩
      refine ⟨x+a, by rw [hf]; omega, ?_⟩
      rwa [← bit_shift]
    · symm
      refine ae_eq_of_subset_of_measure_ge ?_ he.le ha.nullMeasurableSet (measure_ne_top _ _)
      rintro w ⟨x,hx,hb⟩
      refine ⟨x-a, ?_, ?_⟩
      · have hx' := hf (x-a) a
        rw [sub_add_cancel] at hx'
        omega
      · rwa [bit_shift, sub_add_cancel]
  change A ∈ ae μ
  apply (mem_ae_iff_prob_eq_one ha).mpr
  rcases shiftSample_ergodic hd r hν A ha hinv with hz|ho
  · obtain ⟨x, hx⟩ := hk
    have hn : ∀ᵐ w ∂μ, w ∉ A := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    have hc : (fun w => bit w 0) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [(shiftSample_preserving hd r hν (-x)).quasiMeasurePreserving.ae hn] with w hw
      by_contra he
      exact hw ⟨x, hx, by rwa [bit_shift, add_neg_cancel]⟩
    change (∫ w, bit w 0 ∂μ) < 1 at hm
    rw [integral_congr_ae hc] at hm
    simp at hm
  · exact ho

theorem ae_many_vacancies (hd : 0 < d) (r : ℝ≥0) (ν : ProbabilityMeasure (InitialConfig d))
    (hν : IsErgodicInitialLaw ν) (hl : density ν < 1)
    (hn : activityProbability hd r ν = 0) :
    ∀ᵐ w ∂((ν : Measure (InitialConfig d)).prod (stackLaw hd r)),
      ManyVacancies (fun x => bit w x ≠ 1) := by
  have hm := lt_of_le_of_lt (Harmonic.bit_le_density hd r ν hν hn) hl
  unfold ManyVacancies
  simp only [ae_all_iff]
  intro i b S
  let f := fun x : Site d => if b then x i else -(x i)
  obtain ⟨M, hM⟩ := (S.image f).exists_le
  let k := max M 0
  have hf (x y : Site d) : f (x+y) = f x + f y := by
    cases b <;> simp [f, add_comm]
  have hk : ∃ x, k < f x := by
    refine ⟨fun _ => if b then k+1 else -(k+1), ?_⟩
    cases b <;> simp [f]
  filter_upwards [ae_in_halfspace hd r ν hν hm f hf k hk] with w hw
  obtain ⟨y, hy, hb⟩ := hw
  refine ⟨y, fun h => ?_, hb, ?_⟩
  · exact (not_le.mpr hy) ((hM _ (Finset.mem_image_of_mem _ h)).trans (le_max_left _ _))
  · have hp := lt_of_le_of_lt (le_max_right M 0) hy
    cases b <;> simpa [f] using hp

end PC005215
end

-- ActivityLaw
section
open MeasureTheory
open scoped NNReal

namespace PC005215

variable {d : ℕ}

theorem activity_shift (a : Site d) :
    shiftSample a ⁻¹' activityEvent d = activityEvent d := by
  ext w
  have hs (x : Site d) (k : ℕ) :=
    exists_count_shift a x (D := Set.univ) (E := Set.univ)
      (fun _ => Iff.rfl) w (fun n => k ≤ n)
  constructor
  · intro hw x k
    simpa only [sub_add_cancel] using (hs (x-a) k).mp (hw (x-a) k)
  · exact fun hw x k => (hs x k).mpr (hw (x+a) k)

theorem activity_zero_one (hd : 0 < d) (r : ℝ≥0) (ν : ProbabilityMeasure (InitialConfig d))
    (hν : IsErgodicInitialLaw ν) :
    activityProbability hd r ν = 0 ∨ activityProbability hd r ν = 1 :=
  shiftSample_ergodic hd r hν _ (measurableSet_activity d)
    (fun a => Filter.EventuallyEq.of_eq (activity_shift a))

end PC005215
end

-- HarmonicCritical
section
open Filter Topology MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic
open PC005215.Finite.Wired

variable {d : ℕ}

/-- A stationary law that retains its initial mean and has arbitrarily
close active upper laws has zero probability of no visit. -/
theorem zero_unvisited_of_upper (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)
    {ν : ProbabilityMeasure (InitialConfig d)} (hν : IsErgodicInitialLaw ν)
    (hs : ∀ V x, x ∈ V → meanSettled hd r ν V x =
      meanSettled hd r ν (V.image (fun y => y - x)) 0)
    (hu : ∀ ν' : ProbabilityMeasure (InitialConfig d), IsErgodicInitialLaw ν' →
      ∀ V x, x ∈ V → meanUnvisited hd r ν' V x =
        meanUnvisited hd r ν' (V.image (fun y => y - x)) 0)
    {a : ℝ} (hc : Tendsto (fun V => meanSettled hd r ν V 0) atTop (𝓝 a))
    (hρ : density ν ≤ a)
    {Ω : Type*} [MeasurableSpace Ω]
    (hupper : ∀ ε : ℝ, 0 < ε →
      ∃ (ν' : ProbabilityMeasure (InitialConfig d)) (μ : Measure Ω) (η ξ : Ω → InitialConfig d),
      IsProbabilityMeasure μ ∧ MeasurePreserving η μ (ν : Measure _) ∧
      MeasurePreserving ξ μ (ν' : Measure _) ∧ IsErgodicInitialLaw ν' ∧
      (∀ᵐ ω ∂μ, η ω ≤ ξ ω) ∧ activityProbability hd r ν' = 1 ∧
      density ν' < density ν + ε) :
    ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real
      (unvisitedEvent Set.univ 0) = 0 := by
  let b := ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real
    (unvisitedEvent Set.univ 0)
  change b = 0
  by_contra hn
  have hb : 0 < b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  let ε := ((r:ℝ) / (1 + (r:ℝ))) * b
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨ν',μ,η,ξ,hμ,hη,hξ,he,hle,ha,hdens⟩ := hupper ε hε
  have hv : ε ≤ density ν' - density ν := coupled_limit hd r hr hη hξ he hle
    (meanUnvisited_uniform hd r ν (hu ν hν)) hs (hu ν' he) hc hρ
    (meanUnvisited_activity hd r ν' ha 0)
  linarith only [hdens,hv]

end PC005215.Harmonic
end

-- Centered
section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace PC005215.SmoothFlux

noncomputable section

variable {d : ℕ} (hd : 0 < d) (r : ℝ≥0)

def chance : ℝ :=
  ((2 * d : ℝ) * ((r : ℝ) + 1))⁻¹

include hd in
theorem chance_pos : 0 < chance (d := d) r := by
  unfold chance
  positivity

theorem chance_eq (e : Direction d) :
    (instructionPMF hd r).toMeasure.real {some e} = chance (d := d) r := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  unfold instructionPMF
  rw [PMF.normalize_apply, instructionWeight_total]
  simp [instructionWeight, chance, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add]

def delta (e : Direction d) (b : Instruction d) : ℝ :=
  (if b = some e then 1 else 0) - chance (d := d) r

include hd in
theorem delta_bound (e : Direction d) (b : Instruction d) : ‖delta r e b‖ ≤ 1 := by
  have hp := (chance_pos hd r).le
  have hp' : chance (d := d) r ≤ 1 := by rw [← chance_eq hd r e]; exact measureReal_le_one
  rw [Real.norm_eq_abs, abs_le]
  unfold delta
  split <;> constructor <;> linarith

theorem delta_mean (j : Site d × ℕ) (e : Direction d) :
    ∫ τ, delta r e (τ j) ∂stackLaw hd r = 0 := by
  have he : Measurable (fun τ : Stacks d => τ j) := measurable_pi_apply _
  have hh : Measurable (delta r e) := measurable_of_countable _
  rw [← integral_map he.aemeasurable hh.aestronglyMeasurable, stackLaw,
    Measure.infinitePi_map_eval]
  have h : (delta r e) = fun b =>
      ({some e} : Set (Instruction d)).indicator (fun _ => (1 : ℝ)) b -
      chance (d := d) r := by
    ext b
    simp [delta, Set.indicator]
  rw [h, integral_sub ((integrable_const _).indicator (measurableSet_singleton _))
    (integrable_const _), integral_indicator_const _ (measurableSet_singleton _),
    chance_eq,integral_const]
  simp

/-- A test insensitive to one stack entry has zero covariance with its centered indicator. -/
theorem delta_indep (j : Site d × ℕ) (e : Direction d) {f : Stacks d → ℝ}
    (hm : Measurable f)
    (hc : ∀ τ τ', (∀ i ≠ j, τ' i = τ i) → f τ = f τ') :
    ∫ τ, f τ * delta r e (τ j) ∂stackLaw hd r = 0 := by
  let K : Set (Site d × ℕ) := {j}
  let restore (t : (↑(Kᶜ : Set (Site d × ℕ))) → Instruction d) : Stacks d :=
    fun i => if h : i = j then none else t ⟨i,h⟩
  have hr : Measurable restore := by
    apply Measurable.of_eval
    intro i
    by_cases h : i = j
    · simp only [restore, h, ↓reduceDIte]
      exact measurable_const
    simp only [restore, h, ↓reduceDIte]
    exact measurable_pi_apply _
  have hi : iIndepFun (fun i (τ : Stacks d) => τ i) (stackLaw hd r) :=
    iIndepFun_infinitePi (P := fun _ => (instructionPMF hd r).toMeasure)
      (X := fun _ x => x) (fun _ => measurable_id)
  have hp := hi.indepFun_set Kᶜ K disjoint_compl_left (fun i => measurable_pi_apply _)
  have he : Measurable (fun t : K → Instruction d => delta r e (t ⟨j,rfl⟩)) :=
    (measurable_of_countable (delta r e)).comp (measurable_pi_apply _)
  have key := hp.comp (hm.comp hr) he
  have eq : (f ∘ restore) ∘ (fun τ : Stacks d => fun i : ↑(Kᶜ : Set (Site d × ℕ)) => τ i)
      = f := by
    ext τ
    exact (hc _ _ (fun i hi => by simp [restore,hi])).symm
  rw [eq] at key
  have key' : IndepFun f (fun τ : Stacks d => delta r e (τ j)) (stackLaw hd r) := key
  have hδ : Measurable (fun τ : Stacks d => delta r e (τ j)) :=
    (measurable_of_countable (delta r e)).comp (measurable_pi_apply _)
  have h := key'.integral_mul_eq_mul_integral hm.aestronglyMeasurable hδ.aestronglyMeasurable
  rw [delta_mean, mul_zero] at h
  exact h

end
end PC005215.SmoothFlux
end

-- StoppedSquare
section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
namespace PC005215.SmoothFlux

noncomputable section

variable {d : ℕ} (hd : 0 < d) (r : ℝ≥0)
    (x : Site d) (e : Direction d)

def diff (τ : Stacks d) (n : ℕ) : ℝ :=
  (jumpCount τ x e n : ℝ) - chance (d := d) r * n

def residual (n : ℕ) (w : Sample d) : ℝ :=
  diff r x e w.2 (upto x n w)

def cross (n : ℕ) : Sample d → ℝ :=
  (demand x n).indicator (fun w => 2 * diff r x e w.2 n)

def product (n : ℕ) (w : Sample d) : ℝ :=
  cross r x e n w * delta r e (w.2 (x,n))

theorem diff_measurable : Measurable (fun t : Stacks d × ℕ => diff r x e t.1 t.2) := by
  unfold diff
  have h : Measurable (Nat.cast (R := ℝ)) := measurable_of_countable _
  exact (h.comp (jump_measurable x e)).sub
    (measurable_const.mul (h.comp measurable_snd))

theorem residual_measurable (n : ℕ) : Measurable (residual r x e n) :=
  by
    unfold residual
    have h := (diff_measurable r x e).comp (measurable_snd.prodMk (upto_measurable x n))
    simp only [Function.comp_def] at h
    exact h

theorem cross_measurable (n : ℕ) : Measurable (cross r x e n) :=
  (measurable_const.mul ((diff_measurable r x e).comp
    (measurable_snd.prodMk measurable_const))).indicator (measurable_demand x n)

theorem product_measurable (n : ℕ) : Measurable (product r x e n) :=
  (cross_measurable r x e n).mul ((measurable_of_countable (delta r e)).comp
    ((measurable_pi_apply (x,n)).comp measurable_snd))

include hd in
theorem diff_bound (τ : Stacks d) (n : ℕ) : ‖diff r x e τ n‖ ≤ n := by
  have h : (jumpCount τ x e n : ℝ) ≤ n := by
    exact_mod_cast (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)).trans (jumpCount_total_le τ x n)
  have hp := (chance_pos hd r).le
  have hp' : chance (d := d) r ≤ 1 := by rw [← chance_eq hd r e]; exact measureReal_le_one
  rw [Real.norm_eq_abs, abs_le]
  unfold diff
  constructor
  · linarith [mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) (jumpCount τ x e n)]
  · exact sub_le_self _ (by positivity) |>.trans h

include hd in
theorem product_bound (n : ℕ) (w : Sample d) : ‖product r x e n w‖ ≤ 2 * n := by
  rw [product, norm_mul]
  have h : ‖cross r x e n w‖ ≤ 2 * n := by
    by_cases hw : w ∈ demand x n
    · rw [cross, Set.indicator_of_mem hw, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (diff_bound hd r x e _ _) (by norm_num)
    rw [cross, Set.indicator_of_notMem hw, norm_zero]
    positivity
  exact (mul_le_of_le_one_right (norm_nonneg _) (delta_bound hd r e _)).trans h

variable (μ : Measure (InitialConfig d)) [IsProbabilityMeasure μ]

theorem product_integrable (n : ℕ) :
    Integrable (product r x e n) (μ.prod (stackLaw hd r)) :=
  Integrable.of_bound (product_measurable r x e n).aestronglyMeasurable _
    (.of_forall (product_bound hd r x e n))

theorem product_mean (n : ℕ) :
    ∫ w, product r x e n w ∂μ.prod (stackLaw hd r) = 0 := by
  rw [integral_prod _ (product_integrable hd r x e μ n)]
  suffices h : ∀ η : InitialConfig d, ∫ τ, product r x e n (η,τ) ∂stackLaw hd r = 0 by
    simp_rw [h]
    simp
  intro η
  apply delta_indep hd r (x,n) e (f := fun τ => cross r x e n (η,τ))
  · exact (cross_measurable r x e n).comp (measurable_const.prodMk measurable_id)
  intro τ τ' he
  have hd' := demand_replace (η := η) he
  by_cases h : (η,τ) ∈ demand x n
  · rw [cross, Set.indicator_of_mem h, Set.indicator_of_mem (hd'.mp h)]
    have hj : jumpCount τ x e n = jumpCount τ' x e n := by
      unfold jumpCount
      apply Finset.sum_congr rfl
      intro j hj
      rw [he (x,j) (by simp [(Finset.mem_range.mp hj).ne])]
    simp only [diff,hj]
  rw [cross, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hd'.mpr h)]

theorem square_integrable (n : ℕ) :
    Integrable (fun w => residual r x e n w ^ 2) (μ.prod (stackLaw hd r)) := by
  refine Integrable.of_bound ((residual_measurable r x e n).pow_const 2).aestronglyMeasurable
    ((n : ℝ) ^ 2) (.of_forall fun w => ?_)
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (diff_bound hd r x e _ _).trans (by exact_mod_cast upto_le x n w)

theorem upto_integrable (n : ℕ) :
    Integrable (fun w => (upto x n w : ℝ)) (μ.prod (stackLaw hd r)) := by
  have h : Measurable (Nat.cast (R := ℝ)) := measurable_of_countable _
  refine Integrable.of_bound (h.comp (upto_measurable x n)).aestronglyMeasurable
    (n : ℝ) (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast upto_le x n w

include hd in
theorem stopped_step (n : ℕ) (w : Sample d) :
    residual r x e (n+1) w ^ 2 + (upto x n w : ℝ) ≤
      residual r x e n w ^ 2 + (upto x (n+1) w : ℝ) + product r x e n w := by
  by_cases hw : w ∈ demand x n
  · have he : diff r x e w.2 (n+1) =
        diff r x e w.2 n + delta r e (w.2 (x,n)) := by
      simp only [diff,delta,jumpCount,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
      split <;> push_cast <;> ring
    have hb := delta_bound hd r e (w.2 (x,n))
    rw [Real.norm_eq_abs,abs_le] at hb
    simp only [residual,upto,hw,↓reduceIte,upto_of_demand hw,he,Nat.cast_add,Nat.cast_one,
      product,cross,Set.indicator_of_mem hw]
    nlinarith only [hb.1,hb.2]
  simp [residual,upto,hw,product,cross]

/-- The truncated expected count controls its mean-square directional discrepancy. -/
theorem stopped_square (n : ℕ) :
    (∫ w, residual r x e n w ^ 2 ∂μ.prod (stackLaw hd r)) ≤
      ∫ w, (upto x n w : ℝ) ∂μ.prod (stackLaw hd r) := by
  induction n with
  | zero => simp [residual,upto,diff,jumpCount]
  | succ n ih =>
    have H := integral_mono
      ((square_integrable hd r x e μ (n+1)).add (upto_integrable hd r x μ n))
      (((square_integrable hd r x e μ n).add (upto_integrable hd r x μ (n+1))).add
        (product_integrable hd r x e μ n)) (stopped_step hd r x e n)
    have h' : Integrable (fun w => residual r x e n w ^ 2 + (upto x (n+1) w : ℝ))
        (μ.prod (stackLaw hd r)) :=
      (square_integrable hd r x e μ n).add (upto_integrable hd r x μ (n+1))
    simp only [Pi.add_apply] at H
    rw [integral_add (square_integrable hd r x e μ (n+1)) (upto_integrable hd r x μ n),
      integral_add h' (product_integrable hd r x e μ n),
      integral_add (square_integrable hd r x e μ n) (upto_integrable hd r x μ (n+1)),
      product_mean] at H
    linarith only [H,ih]

end
end PC005215.SmoothFlux
end

-- FluxMean
section
open MeasureTheory Filter
open scoped NNReal

namespace PC005215.SmoothFlux

noncomputable section

variable {d : ℕ} (hd : 0 < d) (r : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d))

def gap (w : Sample d) : ℝ := particlesAtOrigin w.1 - bit w 0

theorem bit_integrable (μ : Measure (Sample d)) [IsFiniteMeasure μ] (x : Site d) :
    Integrable (fun w => bit w x) μ := by
  refine Integrable.of_bound (bit_measurable x).aestronglyMeasurable 1 (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (bit_nonneg _ _)]
  exact bit_le _ _

local notation "M" => Measure.prod (ν : Measure (InitialConfig d)) (stackLaw hd r)
local notation "p" => chance (d := d) r

theorem gap_integrable (hν : IsErgodicInitialLaw ν) :
    Integrable gap M := (hν.2.2.comp_fst (stackLaw hd r)).sub (bit_integrable _ _)

theorem fixed_ae (hf : activityProbability hd r ν = 0) :
    ∀ᵐ w ∂M, Fair w.2 ∧ w ∉ activityEvent d := by
  have h : ∀ᵐ w ∂M, Fair w.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fair hd r)
  have h' : ∀ᵐ w ∂M, w ∉ activityEvent d := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using (show M (activityEvent d) = 0 from hf)
  exact h.and h'

include hd in
theorem cap_upto (w : Sample d) (h : Fair w.2 ∧ w ∉ activityEvent d) (n : ℕ) :
    upto 0 n w = min (cap w 0) n := by
  obtain ⟨c,ht,ha,_⟩ := exact_cap hd h.1 h.2
  exact upto_eq ht ha 0 n

theorem mean_upto (hf : activityProbability hd r ν = 0) (n : ℕ) :
    (∫ w, (upto 0 n w : ℝ) ∂M) = ∫ w, ((min (cap w 0) n : ℕ) : ℝ) ∂M := by
  apply integral_congr_ae
  filter_upwards [fixed_ae hd r ν hf] with w h
  rw [cap_upto hd w h]

theorem slope_integrable (hν : IsErgodicInitialLaw ν) (n : ℕ) :
    Integrable (fun w => slope p n (cap w 0) * gap w) M := by
  apply (gap_integrable hd r ν hν).bdd_mul
    ((measurable_of_countable (slope p n)).comp (cap_measurable 0)).aestronglyMeasurable
    (c := 2 * p * n)
  apply Eventually.of_forall
  intro w
  have hp := (chance_pos hd r).le
  have hu : ((min (cap w 0) n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right (cap w 0) n
  change ‖slope p n (cap w 0)‖ ≤ _
  rw [slope,Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)

/-- Truncate every directed edge by the same bounded concave function.
The expected incoming and outgoing transformed flows cancel by translation. -/
theorem weighted_gap (hν : IsErgodicInitialLaw ν) (hf : activityProbability hd r ν = 0) (n : ℕ) :
    (∫ w, slope p n (cap w 0) * gap w ∂M) ≤
      (Fintype.card (Direction d) : ℝ) * ∫ w, (upto 0 n w : ℝ) ∂M := by
  let term (e : Direction d) (w : Sample d) : ℝ :=
    flux p n 0 e w - flux p n (source 0 e) e w + residual r 0 e n w ^ 2
  have hflux (x : Site d) (e : Direction d) : Integrable (flux p n x e) M :=
    flux_integrable (chance_pos hd r).le _ _ _ _
  have hsub (e : Direction d) :
      Integrable (fun w => flux p n 0 e w - flux p n (source 0 e) e w) M :=
    (hflux 0 e).sub (hflux _ _)
  have hterm (e : Direction d) : Integrable (term e) M :=
    (hsub e).add (square_integrable hd r _ _ _ _)
  calc
    _ ≤ ∫ w, ∑ e, term e w ∂M := by
      apply integral_mono_ae (slope_integrable hd r ν hν n)
        (integrable_finsetSum _ (fun e _ => hterm e))
      filter_upwards [fixed_ae hd r ν hf] with w h
      obtain ⟨c,ht,ha,hbit⟩ := exact_cap hd h.1 h.2
      simp only [term,flux,residual,diff,cap_upto hd w h,gap,hbit]
      exact net ht (chance_pos hd r).le n 0
    _ = ∑ e, ∫ w, term e w ∂M :=
      integral_finsetSum _ (fun e _ => hterm e)
    _ ≤ ∑ _e : Direction d, ∫ w, (upto 0 n w : ℝ) ∂M := by
      apply Finset.sum_le_sum
      intro e _
      unfold term
      rw [integral_add (hsub e) (square_integrable hd r _ _ _ _),
        integral_sub (hflux 0 e) (hflux (source 0 e) e),
        flux_mean (shiftSample_preserving hd r hν) p n (source 0 e) e,sub_self,zero_add]
      exact stopped_square hd r _ _ _ _
    _ = _ := by simp

end
end PC005215.SmoothFlux
end

-- Conservation
section
open MeasureTheory Filter Topology
open scoped NNReal

namespace PC005215.SmoothFlux

noncomputable section

variable {d : ℕ} (hd : 0 < d) (r : ℝ≥0)
    (ν : ProbabilityMeasure (InitialConfig d))

local notation "M" => Measure.prod (ν : Measure (InitialConfig d)) (stackLaw hd r)
local notation "p" => chance (d := d) r
local notation "k" => (Fintype.card (Direction d) : ℝ)

/-- At finite rows this multiplier tends to zero and never exceeds one.
Its integral therefore vanishes even for heavy-tailed row lengths. -/
theorem lost_mean {μ : Measure (Sample d)} {g : Sample d → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n : ℕ => ∫ w, (((min (cap w 0) n : ℕ) : ℝ) / n) * g w ∂μ)
      atTop (𝓝 0) := by
  let F (n : ℕ) (w : Sample d) : ℝ := (((min (cap w 0) n : ℕ) : ℝ) / n) * g w
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have h : Measurable (fun j : ℕ => ((min j n : ℕ) : ℝ) / n) := measurable_of_countable _
    exact (h.comp (cap_measurable 0)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ w ∂μ, ‖F n w‖ ≤ ‖g w‖ := by
    refine Eventually.of_forall fun w => ?_
    unfold F
    rw [norm_mul, Real.norm_of_nonneg (by positivity :
      0 ≤ ((min (cap w 0) n : ℕ) : ℝ) / n)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact div_le_one_of_le₀ (by exact_mod_cast min_le_right (cap w 0) n) (by positivity)
  have hl (w : Sample d) : Tendsto (fun n => F n w) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop.const_div_atTop (cap w 0 : ℝ)).mul_const (g w)
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (cap w 0)] with n hn
    simp only [F,min_eq_left hn]
  have ht := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    _ hm hg.norm hb (.of_forall hl)
  simpa only [integral_zero] using ht

theorem gap_nonpos (hν : IsErgodicInitialLaw ν) (hf : activityProbability hd r ν = 0) :
    (∫ w, gap w ∂M) ≤ 0 := by
  have hg := gap_integrable hd r ν hν
  have h : Integrable (fun w => 2 * p * gap w + k) M :=
    (hg.const_mul _).add (integrable_const _)
  suffices H : 2 * p * (∫ w, gap w ∂M) ≤ 0 by
    exact nonpos_of_mul_nonpos_right H (mul_pos (by norm_num) (chance_pos hd r))
  apply ge_of_tendsto (lost_mean h)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he (w : Sample d) :
      (((min (cap w 0) n : ℕ) : ℝ) / n) * (2 * p * gap w + k) =
      (2 * p * n * gap w - slope p n (cap w 0) * gap w +
        k * ((min (cap w 0) n : ℕ) : ℝ)) / n := by
    unfold slope
    ring
  have hu : Integrable (fun w : Sample d => ((min (cap w 0) n : ℕ) : ℝ)) M :=
    Integrable.of_bound ((measurable_of_countable (fun j : ℕ => ((min j n : ℕ) : ℝ))).comp
      (cap_measurable 0)).aestronglyMeasurable (n : ℝ)
        (.of_forall fun w => by
          change ‖((min (cap w 0) n : ℕ) : ℝ)‖ ≤ n
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast min_le_right (cap w 0) n)
  have hi : Integrable (fun w => 2 * p * n * gap w - slope p n (cap w 0) * gap w) M :=
    (hg.const_mul _).sub (slope_integrable hd r ν hν n)
  simp_rw [he]
  rw [integral_div, integral_add hi (hu.const_mul _),
    integral_sub (hg.const_mul _) (slope_integrable hd r ν hν n),
    integral_const_mul,integral_const_mul,← mean_upto hd r ν hf n]
  apply (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr
  linarith only [weighted_gap hd r ν hν hf n]

/-- Under fixation, no positive expected mass is lost at infinity. -/
theorem density_le_bit (hν : IsErgodicInitialLaw ν) (hf : activityProbability hd r ν = 0) :
    density ν ≤ ∫ w, bit w 0 ∂M := by
  have h := gap_nonpos hd r ν hν hf
  unfold gap at h
  rw [integral_sub (hν.2.2.comp_fst (stackLaw hd r)) (bit_integrable _ _),
    integral_fun_fst] at h
  simpa [density] using sub_nonpos.mp h

end
end PC005215.SmoothFlux
end

-- Sprinkle
section
open MeasureTheory ProbabilityTheory

namespace PC005215

variable {d : ℕ} {ν : ProbabilityMeasure (InitialConfig d)}

/-- Add one particle at each site whose independent mark is true. -/
def sprinkle (ω : InitialConfig d × (Site d → Bool)) : InitialConfig d :=
  fun x => ω.1 x + (if ω.2 x then 1 else 0)

theorem measurable_sprinkle : Measurable (sprinkle (d := d)) := by
  refine Measurable.of_eval fun x => ?_
  exact ((measurable_pi_apply x).comp measurable_fst).add
    ((measurable_of_countable (fun b : Bool => if b then (1 : ℕ) else 0)).comp
      ((measurable_pi_apply x).comp measurable_snd))

/-- Pull the mean back to the product. Only the mark at the origin enters this computation. -/
theorem sprinkle_mean (hν : IsErgodicInitialLaw ν) (p : unitInterval)
    {ν' : ProbabilityMeasure (InitialConfig d)}
    (hξ : MeasurePreserving sprinkle
      ((ν : Measure (InitialConfig d)).prod
        (Measure.infinitePi fun _ : Site d => bernoulliMeasure true false p))
      (ν' : Measure (InitialConfig d))) :
    Integrable particlesAtOrigin (ν' : Measure (InitialConfig d)) ∧ density ν' = density ν + p := by
  let m := bernoulliMeasure true false p
  let μ := (ν : Measure (InitialConfig d)).prod (Measure.infinitePi fun _ : Site d => m)
  let bit : InitialConfig d × (Site d → Bool) → Bool := fun ω => ω.2 0
  have hbit : MeasurePreserving bit μ m :=
    (measurePreserving_eval_infinitePi (fun _ : Site d => m) 0).comp measurePreserving_snd
  have hη : MeasurePreserving Prod.fst μ (ν : Measure (InitialConfig d)) := measurePreserving_fst
  let val : Bool → ℝ := fun b => if b then 1 else 0
  have hi := integrable_bernoulliMeasure true false p val
  have he : particlesAtOrigin ∘ (sprinkle (d := d)) =
      (particlesAtOrigin ∘ Prod.fst) + (val ∘ bit) := by
    funext ω
    cases h : ω.2 0 <;> simp [particlesAtOrigin, sprinkle, bit, val, h]
  have hm : Measurable (particlesAtOrigin (d := d)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_pi_apply 0)
  have hf := hη.hasLaw.integrable_comp hν.2.2
  have hg := hbit.hasLaw.integrable_comp hi
  constructor
  · apply (hξ.integrable_comp hm.aestronglyMeasurable).mp
    rw [he]
    exact hf.add hg
  · unfold density
    rw [← hξ.hasLaw.integral_comp hm.aestronglyMeasurable, he, integral_add' hf hg,
      hη.hasLaw.integral_comp hν.2.2.aestronglyMeasurable,
      hbit.hasLaw.integral_comp hi.aestronglyMeasurable, integral_bernoulliMeasure]
    simp [val]

/-- A shift-equivariant map of the marked system sends an ergodic law to an ergodic law. -/
private theorem sprinkle_factor {μ : Measure (InitialConfig d × (Site d → Bool))}
    {ν' : ProbabilityMeasure (InitialConfig d)}
    (hξ : MeasurePreserving sprinkle μ (ν' : Measure (InitialConfig d)))
    (hi : Integrable particlesAtOrigin (ν' : Measure (InitialConfig d)))
    (hs : ∀ a : Site d, MeasurePreserving
      (Prod.map (translate a) (fun (τ : Site d → Bool) i => τ (i + a))) μ μ)
    (he : ∀ A, MeasurableSet A →
      (∀ a : Site d, (Prod.map (translate a) (fun (τ : Site d → Bool) i => τ (i + a))) ⁻¹' A =ᵐ[μ] A) →
      μ A = 0 ∨ μ A = 1) : IsErgodicInitialLaw ν' := by
  refine ⟨fun a => ?_, fun A hA ha => ?_, hi⟩
  · have ht : Measurable (translate a) := Measurable.of_eval fun x => measurable_pi_apply (x + a)
    refine ⟨ht, ?_⟩
    rw [← hξ.map_eq, Measure.map_map ht hξ.measurable, hξ.map_eq]
    exact (hξ.comp (hs a)).map_eq
  · rw [← hξ.measure_preimage hA.nullMeasurableSet]
    exact he _ (hξ.measurable hA) fun a => hξ.quasiMeasurePreserving.preimage_ae_eq (ha a)

/-- Coupling with an ergodic law of arbitrarily close, strictly greater density. -/
theorem exists_sprinkle (hd : 0 < d) (hν : IsErgodicInitialLaw ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν' : ProbabilityMeasure (InitialConfig d))
      (μ : Measure (InitialConfig d × (Site d → Bool)))
      (η ξ : InitialConfig d × (Site d → Bool) → InitialConfig d),
      IsProbabilityMeasure μ ∧ MeasurePreserving η μ (ν : Measure _) ∧
      MeasurePreserving ξ μ (ν' : Measure _) ∧ IsErgodicInitialLaw ν' ∧
      (∀ᵐ ω ∂μ, η ω ≤ ξ ω) ∧ density ν < density ν' ∧ density ν' < density ν + ε := by
  obtain ⟨δ, hδ, hlt⟩ := exists_between (lt_min hε zero_lt_one)
  let p : unitInterval := ⟨δ, hδ.le, (hlt.trans_le (min_le_right _ _)).le⟩
  let m := bernoulliMeasure true false p
  let μ := (ν : Measure (InitialConfig d)).prod (Measure.infinitePi fun _ : Site d => m)
  let ν' : ProbabilityMeasure (InitialConfig d) :=
    ⟨μ.map sprinkle, (Measure.isProbabilityMeasure_map_iff
      measurable_sprinkle.aemeasurable).mpr inferInstance⟩
  have hξ : MeasurePreserving sprinkle μ (ν' : Measure (InitialConfig d)) :=
    ⟨measurable_sprinkle, rfl⟩
  obtain ⟨hi, hdens⟩ := sprinkle_mean hν p hξ
  refine ⟨ν', μ, Prod.fst, sprinkle, inferInstance, measurePreserving_fst, hξ, ?_,
    Filter.Eventually.of_forall (fun ω x => Nat.le_add_right _ _), ?_, ?_⟩
  · refine sprinkle_factor hξ hi (fun a => (hν.1 a).prod
      (Marked.preserving m (add_left_injective a))) ?_
    exact Marked.ergodic_prod (ν : Measure (InitialConfig d)) m translate
      (fun a i => i + a) hν.1 add_left_injective (Marked.site_separate hd) hν.2.1
  · rw [hdens]
    exact lt_add_of_pos_right _ hδ
  · rw [hdens]
    exact add_lt_add_right (hlt.trans_le (min_le_left _ _)) _

end PC005215
end

-- HarmonicConclusion
section
open MeasureTheory
open scoped NNReal

namespace PC005215.Harmonic

variable {d : ℕ}

/-- If the critical input were to fixate, almost every realization
would admit a legal finite list that topples the origin. -/
theorem critical_visit (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)
    {ρc : ℝ} (hcrit : IsCriticalDensity hd r ρc)
    {ν : ProbabilityMeasure (InitialConfig d)} (hν : IsErgodicInitialLaw ν)
    (hden : density ν = ρc) (hnon : activityProbability hd r ν = 0) :
    ((ν : Measure (InitialConfig d)).prod (stackLaw hd r)).real
      (Finite.Wired.unvisitedEvent Set.univ 0) = 0 := by
  refine zero_unvisited_of_upper (Ω := InitialConfig d × (Site d → Bool)) hd r hr hν
    (meanSettled_shift hd r ν hν) (meanUnvisited_shift hd r)
    (meanSettled_tendsto hd r ν hnon) (SmoothFlux.density_le_bit hd r ν hν hnon) ?_
  intro ε hε
  obtain ⟨ν',μ,η,ξ,hμ,hη,hξ,he,hle,hlt,hu⟩ := exists_sprinkle hd hν hε
  exact ⟨ν',μ,η,ξ,hμ,hη,hξ,he,hle,(hcrit.2.2 ν' he).2 (hden ▸ hlt),hu⟩

end PC005215.Harmonic
end

-- Final
section
open MeasureTheory Filter
open scoped NNReal ENNReal
namespace PC005215

variable {d : ℕ}

/-- An input with a vacant origin can be chosen in any full-measure set. -/
theorem choose_vacant {ν : ProbabilityMeasure (InitialConfig d)} (hν : IsErgodicInitialLaw ν)
    (hl : density ν < 1) {P : InitialConfig d → Prop}
    (hp : ∀ᵐ η ∂(ν : Measure (InitialConfig d)), P η) : ∃ η, η 0 = 0 ∧ P η := by
  by_contra h
  have hpos : ∀ᵐ η ∂(ν : Measure (InitialConfig d)), (1 : ℝ) ≤ particlesAtOrigin η := by
    filter_upwards [hp] with η hη
    have hne : η 0 ≠ 0 := fun he => h ⟨η, he, hη⟩
    unfold particlesAtOrigin
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
  have hi := integral_mono_ae (integrable_const _) hν.2.2 hpos
  apply hl.not_ge
  simpa only [density, integral_const, probReal_univ, one_smul] using hi

theorem no_critical_fixation (hd : 0 < d) (r : ℝ≥0) (hr : 0 < r)
    {ρc : ℝ} (hc : IsCriticalDensity hd r ρc)
    {ν : ProbabilityMeasure (InitialConfig d)} (hν : IsErgodicInitialLaw ν)
    (he : density ν = ρc) (hn : activityProbability hd r ν = 0) : False := by
  let μ := (ν : Measure (InitialConfig d)).prod (stackLaw hd r)
  let U := Finite.Wired.unvisitedEvent (d := d) Set.univ 0
  have hl := he.trans_lt hc.2.1
  have hu : μ U = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (Harmonic.critical_visit hd r hr hc hν he hn)
  have hvisit : ∀ᵐ w ∂μ, w ∉ U := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hu
  have hfix : ∀ᵐ w ∂μ, w ∉ activityEvent d := by
    rw [ae_iff]
    simp only [not_not, Set.ofPred_mem_eq]
    exact hn
  obtain ⟨η, h0, hη⟩ := choose_vacant hν hl (Measure.ae_ae_of_ae_prod
    (hvisit.and (hfix.and (ae_many_vacancies hd r ν hν hl hn))))
  obtain ⟨τ,hf,⟨_,ha,hv⟩,hall⟩ :=
    ((ae_fair hd r).and (hη.and (ae_finite_changes hd r hr
      (P := fun σ => (η, σ) ∉ U) (hη.mono fun _ h => h.1)))).exists
  obtain ⟨c, ht, _, hb⟩ := SmoothFlux.exact_cap (w := (η,τ)) hd hf ha
  have hvac : ManyVacancies (fun y => (c y).mass = 0) := by
    intro i b S
    obtain ⟨y, hy, hne, hside⟩ := hv i b S
    refine ⟨y, hy, ?_, hside⟩
    have hm := Cell.mass_le_one (ht y).2
    by_contra hz
    have h1 : (c y).mass = 1 := by omega
    exact hne (by rw [hb y, h1, Nat.cast_one])
  obtain ⟨F, word, hw⟩ := ht.rewrite_zero h0 hvac
  let σ : Stacks d := fun j => if h : j ∈ F then word ⟨j,h⟩ else τ j
  have hout : ∀ j ∉ F, σ j = τ j := by
    intro j hj
    simp [σ, hj]
  obtain ⟨u, hu, hz⟩ := hw σ (fun i => by simp [σ, i.property]) hout
  apply hall F σ hout
  intro l h
  exact no_visit_of_zero_budget hu hz h

end PC005215

open PC005215 in
theorem critical_nonfixation {d : ℕ} (hd : 0 < d) (sleepRate : ℝ≥0)
    (hSleep : 0 < sleepRate) (ρc : ℝ) (hCritical : IsCriticalDensity hd sleepRate ρc)
    (ν : ProbabilityMeasure (InitialConfig d)) (hLaw : IsErgodicInitialLaw ν)
    (hDensity : density ν = ρc) :
    activityProbability hd sleepRate ν = 1 := by
  exact (activity_zero_one hd sleepRate ν hLaw).resolve_left
    (no_critical_fixation hd sleepRate hSleep hCritical hLaw hDensity)
end
