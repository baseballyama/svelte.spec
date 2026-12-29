// Executable reference model of the reactivity machine of the specification (Annex D.2).
//
// Every abstract operation of spec/07-reactivity (and the rune-level operations of spec/04-state and
// spec/05-derived-effects that the differential tester needs) is implemented here by one function with the same
// name. Each numbered comment is the step of the algorithm with that number, in the clause cited above the
// function. The model is deliberately naive: it uses the records and Lists of the specification as they are
// written, and has no dependency on svelte.
//
// Scope: runes mode, experimental async mode off, no DOM (so no block, branch or render effects other than what the
// algorithms mention), no error boundaries, no eager effects, no abort signals, no legacy mode. Operations that only
// matter for those features are implemented as far as their steps apply to this scope; the rest is marked
// "out of scope" where it occurs.

// ---------------------------------------------------------------------------------------------------------------
// Errors

export class SvelteRuntimeError extends Error {
	/** @param {string} code */
	constructor(code) {
		super(code);
		this.code = code;
	}
}

/** "Emit a runtime warning with code `c`": the reference prints the documentation URL in production mode */
export function EmitWarning(code) {
	console.warn(`https://svelte.dev/e/${code}`);
}

/** "Throw a runtime error with code `c`" (sec-algorithm-conventions) */
function ThrowRuntimeError(code) {
	throw new SvelteRuntimeError(code);
}

// ---------------------------------------------------------------------------------------------------------------
// Variants (NOT part of the specification, all off by default). Each one replaces one step that a disagreement puts in
// doubt. The differential tester only enables them to find the cause of a disagreement (02-model.md): a disagreement
// that disappears when a step of the model is replaced is caused by that step, not by the reference.

export const variants = {
	/**
	 * MarkReactions step 1.a as before: "If the runes flag is false and r is ActiveEffect, continue." (a write marks the
	 * running effect in runes mode, like `mark_reactions` in the reference); and WeakenPreviousMarks does
	 * nothing (a write by a nested run to a signal that only the previous run read leaves the running effect dirty)
	 */
	'mark-running-effect': false,
	/**
	 * The steps of the specification before the invariant check (sec-reactivity-invariants) showed that they lose updates,
	 * as the reference still does. Each restores one former step, so that a disagreement with the reference can be
	 * attributed to it (interventions.js).
	 *
	 * `innermost-run-disconnect`: RemoveReaction step 2 as before: "... and signal is not among the reads of the run in
	 * progress of ActiveReaction, then" (only the innermost run, like `remove_reaction` in the reference)
	 */
	'innermost-run-disconnect': false,
	/** `drop-nested-batch`: ProcessBatch step 6 as before: "Set CurrentBatch to null." (also a batch of a nested flush) */
	'drop-nested-batch': false,
	/**
	 * `versions-at-commit`: CommitDependencies step 3 as before: the version of each signal is the one it has when the run
	 * ends, not the one its first tracked read saw (like `update_dependencies` in the reference); so step 7.c of
	 * UpdateReaction never finds a change either
	 */
	'versions-at-commit': false,
	/** `clean-before-teardown`: RunEffect sets the status to clean before the children and the teardown, as before */
	'clean-before-teardown': false,
	/** `drop-teardown-of-destroyed-run`: RunEffect step 8 as before: the teardown of a run whose effect was destroyed
	 * during the run is stored and never called */
	'drop-teardown-of-destroyed-run': false,
	/** `keep-teardown-after-call`: RunTeardown without step 3: [[Teardown]] keeps the function it called, so a run that
	 * throws leaves it in place and it is called again (like `execute_effect_teardown` in the reference) */
	'keep-teardown-after-call': false,
	/** `no-schedule-on-attach`: CreateEffect without step 6.b */
	'no-schedule-on-attach': false,
	/** `reset-rounds-in-nested-flush`: FlushBatch step 4 as before: every FlushBatch, also a nested one, sets the flush
	 * round counter to 0 (like `flush` in batch.js) */
	'reset-rounds-in-nested-flush': false,
	/** `collect-twice`: TraverseEffectTree step 2.d as before: a user effect that the traversal created, which CreateEffect
	 * step 4.a has already collected, is collected again (like `#traverse` in batch.js) */
	'collect-twice': false
};

// ---------------------------------------------------------------------------------------------------------------
// Agent state (sec-reactivity-agent-state)

/** The round limit of sec-reactivity-update-depth: the reference throws on round 1002 (NOTE of batch.depth-limit). */
export const ROUND_LIMIT = 1000;

/** The hard limit of ProcessBatch step 5.a.ii, which the reference does not have (sec-annex-f-update-depth-boundary). */
export const HARD_ROUND_LIMIT = 2 * ROUND_LIMIT;

let id_counter = 0;

/** @type {any} */
export const agent = {
	ActiveReaction: null,
	ActiveEffect: null,
	Untracking: false,
	WriteVersion: 1,
	CurrentBatch: null,
	ProcessingBatch: null,
	/**
	 * (02-model.md, finding 9) the batch whose commit defers the effects invalidated by writes
	 * (ScheduleEffect step 3): ProcessingBatch, except that a nested Flush does not end it
	 */
	ViewBatch: null,
	IsFlushingSync: false,
	CollectedEffects: null,
	TraversalUpdates: null,
	EagerBlocks: null,
	/** the current run record (the record of the innermost UpdateReaction in progress) */
	CurrentRun: null,
	TeardownView: null,
	/** the teardown views saved by enclosing FlushBatch operations (for TeardownWrite step 1) */
	SavedTeardownViews: [],
	InTeardown: false,
	/** (model) the versions read by an evaluation of a derived in the teardown view */
	ViewReads: null,
	/** "the flush round counter" of ProcessBatch step 5.a */
	FlushRoundCounter: 0,
	/** FlushCount: the number of FlushBatch operations started (CreateEffect step 6.b) */
	FlushCount: 0,
	/** (model) the number of FlushBatch operations in progress (FlushBatch step 4) */
	FlushDepth: 0,
	/** (model) the branch and root effects that the FlushBatch in progress has marked (FlushBatch step 3.b.i) */
	Marked: [],
	/** (model) all effects, for FlushBatch step 3.b.ii @type {any[]} */
	Effects: [],
	/** "the effect most recently scheduled" of ProcessBatch step 5.a.ii: the last argument of ScheduleEffect */
	LastScheduledEffect: null,
	/** the runes flag (sec-reactivity-agent-state); the model only covers runes mode */
	RunesFlag: true,
	/** the current component context; the model never has one */
	ComponentContext: null
};

/** Reset the agent state between programs (the specification has one agent per realm). */
export function ResetAgent() {
	agent.ActiveReaction = null;
	agent.ActiveEffect = null;
	agent.Untracking = false;
	agent.WriteVersion = 1;
	agent.CurrentBatch = null;
	agent.ProcessingBatch = null;
	agent.ViewBatch = null;
	agent.IsFlushingSync = false;
	agent.CollectedEffects = null;
	agent.TraversalUpdates = null;
	agent.EagerBlocks = null;
	agent.CurrentRun = null;
	agent.TeardownView = null;
	agent.SavedTeardownViews = [];
	agent.InTeardown = false;
	agent.ViewReads = null;
	agent.FlushRoundCounter = 0;
	agent.FlushCount = 0;
	agent.FlushDepth = 0;
	agent.Marked = [];
	agent.Effects = [];
	agent.LastScheduledEffect = null;
	id_counter = 0;
}

/** The internal *uninitialized* marker of sec-reactivity-derived-records. */
export const UNINITIALIZED = Symbol('uninitialized');

const isDerived = (x) => x !== null && x.type === 'derived';
const isSource = (x) => x !== null && x.type === 'source';
const isEffect = (x) => x !== null && x.type === 'effect';

/** "connected" (sec-reactivity-connection): effects always are, deriveds when [[Connected]] is true */
function isConnected(reaction) {
	return isEffect(reaction) ? true : reaction.Connected;
}

/** "reaction is running": an UpdateReaction of it is in progress */
function isRunning(reaction) {
	for (let run = agent.CurrentRun; run !== null; run = run.Saved) {
		if (run.Reaction === reaction) return true;
	}
	return false;
}

/** The run record of the run of reaction in progress (innermost), or null */
function runOf(reaction) {
	for (let run = agent.CurrentRun; run !== null; run = run.Saved) {
		if (run.Reaction === reaction) return run;
	}
	return null;
}

/** "signal is an owned source of reaction" (sec-reactivity-owned-sources) */
function isOwnedSourceOf(signal, reaction) {
	if (reaction === null) return false;
	const run = runOf(reaction);
	return run !== null && run.Owned.includes(signal);
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-versions

/** NewVersion ( ) (sec-newversion) */
export function NewVersion() {
	// 1. Set WriteVersion to WriteVersion + 1.
	agent.WriteVersion = agent.WriteVersion + 1;
	// 2. Return WriteVersion.
	return agent.WriteVersion;
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-equality

/** StrictEquals ( a, b ) (sec-strictequals) */
export function StrictEquals(a, b) {
	// 1. Return IsStrictlyEqual(a, b).
	return a === b;
}

/** SafeEquals ( a, b ) (sec-safeequals) — legacy mode only, included for completeness */
export function SafeEquals(a, b) {
	// 1. If a is NaN, return true if b is NaN, false otherwise.
	if (a !== a) return b !== b;
	// 2. If IsStrictlyEqual(a, b) is false, return false.
	if (a !== b) return false;
	// 3. If a is an Object (including a function), return false.
	if (a !== null && (typeof a === 'object' || typeof a === 'function')) return false;
	// 4. Return true.
	return true;
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-sources

/** CreateSource ( v [ , equals ] ) (sec-createsource) */
export function CreateSource(v, equals) {
	// 1. If equals is not present, set equals to StrictEquals.
	if (equals === undefined) equals = StrictEquals;
	// 2. Let source be a new source with [[Value]] v, [[Version]] 0, [[Equals]] equals, [[Reactions]] a new empty
	//    List, [[IsError]] false.
	const source = {
		type: 'source',
		id: ++id_counter,
		Value: v,
		Version: 0,
		Equals: equals,
		Reactions: [],
		IsError: false
	};
	// 3. If ActiveReaction is not null, and ActiveReaction is a derived or (experimental async mode is off and
	//    ActiveReaction is running), append source to the owned sources of the running reaction.
	const ar = agent.ActiveReaction;
	if (ar !== null && (isDerived(ar) || isRunning(ar))) {
		const run = runOf(ar);
		if (run !== null) run.Owned.push(source);
	}
	// 4. Return source.
	return source;
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-derived-records

/** CreateDerived ( fn [ , equals ] ) (sec-createderived) */
export function CreateDerived(fn, equals) {
	// 1. If equals is not present, set equals to StrictEquals.
	if (equals === undefined) equals = StrictEquals;
	// 2. Let derived be a new derived with ...
	const derived = {
		type: 'derived',
		id: ++id_counter,
		Value: UNINITIALIZED,
		Version: 0,
		Equals: equals,
		Reactions: [],
		IsError: false,
		Fn: fn,
		Deps: [],
		Status: 'dirty',
		Connected: false,
		Owner: agent.ActiveEffect,
		OwnedEffects: [],
		HasRun: false,
		AbortController: null,
		/** the assigned-value mark (sec-derived); never set by this model (no writable deriveds) */
		Assigned: false
	};
	// 3. If ActiveReaction is not null, experimental async mode is off, and ActiveReaction is a derived or is running,
	//    append derived to the owned sources of the running reaction.
	const ar = agent.ActiveReaction;
	if (ar !== null && (isDerived(ar) || isRunning(ar))) {
		const run = runOf(ar);
		if (run !== null) run.Owned.push(derived);
	}
	// 4. Return derived.
	return derived;
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-tracking

/** Get ( signal ) (sec-get) */
export function Get(signal) {
	let tracked = false;
	// 1. If ActiveReaction is not null and Untracking is false, then
	if (agent.ActiveReaction !== null && agent.Untracking === false) {
		// a. If ActiveEffect is not null and ActiveEffect has been destroyed, do nothing.
		if (agent.ActiveEffect !== null && agent.ActiveEffect.Destroyed) {
			// nothing
		}
		// b. Else, if signal is an owned source of ActiveReaction, do nothing.
		else if (isOwnedSourceOf(signal, agent.ActiveReaction)) {
			// nothing
		}
		// c. Else, perform AddDependency(ActiveReaction, signal).
		else {
			AddDependency(agent.ActiveReaction, signal);
			tracked = true;
		}
	}
	// 2. If InTeardown is true, then
	if (agent.InTeardown === true) {
		// a. Let held be TeardownValue(signal).
		const held = TeardownValue(signal);
		// (the versions read by a derived evaluated in the teardown view, see TeardownValue step 3.c)
		if (agent.ViewReads !== null && agent.Untracking === false) {
			agent.ViewReads.push(held !== EMPTY ? held.Version : signal.Version);
		}
		// b. If held is not empty, then
		if (held !== EMPTY) {
			// i. If held is an error value, throw held's value.
			if (held.IsError) throw held.Value;
			// ii. Return held's value.
			return held.Value;
		}
	}
	// 3. If signal is a derived, then
	if (isDerived(signal)) {
		// a. Let shouldConnect be true if signal.[[Connected]] is false, Untracking is false, ActiveReaction is not
		//    null and ActiveReaction is connected; otherwise false.
		const shouldConnect =
			signal.Connected === false &&
			agent.Untracking === false &&
			agent.ActiveReaction !== null &&
			isConnected(agent.ActiveReaction);
		// b. Let hadRun be signal.[[HasRun]].
		const hadRun = signal.HasRun;
		// c. If shouldConnect is true, set signal.[[Connected]] to true.
		if (shouldConnect) signal.Connected = true;
		// d. Let updated be Completion(UpdateDerived(signal)).
		try {
			UpdateDerived(signal);
		} finally {
			// e. If shouldConnect is true and hadRun is true, perform ? Reconnect(signal).
			if (shouldConnect && hadRun) Reconnect(signal);
			// f. Perform ? updated.
		}
	}
	// 4. If step 1.c was performed and the run of ActiveReaction in progress has no read version for signal, set it
	//    to signal.[[Version]] (the version that the first tracked read saw, sec-commitdependencies).
	if (tracked) {
		const run = runOf(agent.ActiveReaction);
		if (run !== null && !run.ReadVersions.has(signal)) run.ReadVersions.set(signal, signal.Version);
	}
	// 5. If signal.[[IsError]] is true, throw signal.[[Value]].
	if (signal.IsError) throw signal.Value;
	// 6. Return signal.[[Value]].
	return signal.Value;
}

/** AddDependency ( reaction, signal ) (sec-adddependency) */
export function AddDependency(reaction, signal) {
	// 1. Let run be the record of the run of reaction in progress.
	const run = runOf(reaction);
	if (run === null) return; // (cannot happen: ActiveReaction is always running)
	// 2. If run.[[Reads]] contains signal, return.
	if (run.Reads.includes(signal)) return;
	// 3. Append signal to run.[[Reads]].
	run.Reads.push(signal);
}

/** Untrack ( fn ) (sec-untrack) */
export function Untrack(fn) {
	// 1. Let previous be Untracking.
	const previous = agent.Untracking;
	// 2. Set Untracking to true.
	agent.Untracking = true;
	// 3. Let result be Completion(Call(fn, undefined)).
	try {
		return fn();
	} finally {
		// 4. Set Untracking to previous.
		agent.Untracking = previous;
		// 5. Return ? result.
	}
}

/** Reconnect ( derived ) (sec-reconnect) */
export function Reconnect(derived) {
	// 1. Perform ? ResumeOwnedEffects(derived).
	ResumeOwnedEffects(derived);
	// 2. Set derived.[[Connected]] to true.
	derived.Connected = true;
	// 3. For each (dep, version) of derived.[[Deps]], do
	for (const { signal: dep } of derived.Deps) {
		// a. If dep.[[Reactions]] does not contain derived, append derived to dep.[[Reactions]].
		if (!dep.Reactions.includes(derived)) dep.Reactions.push(derived);
		// b. If dep is a derived and dep.[[Connected]] is false, perform ? Reconnect(dep).
		if (isDerived(dep) && dep.Connected === false) Reconnect(dep);
	}
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-writes

/** Set ( source, value ) (sec-set) */
export function Set_(source, value) {
	// 1. Perform ? CheckMutation(source).
	CheckMutation(source);
	// 2. Return InternalSet(source, value, user).
	return InternalSet(source, value, 'user');
}
export { Set_ as Set };

/** CheckMutation ( source ) (sec-checkmutation) */
export function CheckMutation(source) {
	const ar = agent.ActiveReaction;
	// 1. If ActiveReaction is null, return unused.
	if (ar === null) return;
	// 2. If Untracking is true and ActiveReaction is not an eager effect, return unused.
	if (agent.Untracking === true && !(isEffect(ar) && ar.Kind === 'eager')) return;
	// 3. If the runes flag is false, return unused.
	if (agent.RunesFlag === false) return;
	// 4. If ActiveReaction is a derived, a block effect, an async reaction or an eager effect, and source is not an
	//    owned source of ActiveReaction, then
	if (
		(isDerived(ar) || (isEffect(ar) && (ar.Kind === 'block' || ar.Kind === 'eager'))) &&
		!isOwnedSourceOf(source, ar)
	) {
		// a. Throw a runtime error with code `state_unsafe_mutation`.
		ThrowRuntimeError('state_unsafe_mutation');
	}
	// 5. Return unused.
}

/** InternalSet ( source, value, origin ) (sec-internalset) */
export function InternalSet(source, value, origin) {
	// 1. If source.[[IsError]] is false and source.[[Equals]](value, source.[[Value]]) is true, then
	if (source.IsError === false && source.Equals(value, source.Value) === true) {
		// a. If InTeardown is true, perform TeardownWrite(source).
		if (agent.InTeardown === true) TeardownWrite(source);
		// b. Return value.
		return value;
	}
	// 2. Let batch be EnsureBatch().
	const batch = EnsureBatch();
	// 3. If source is a derived whose [[Status]] is dirty and that has no assigned value, perform
	//    ExecuteDerived(source). (out of scope: writable deriveds)
	if (isDerived(source) && source.Status === 'dirty' && !source.Assigned) ExecuteDerived(source);
	// 4. Perform RecordPreviousValue(batch, source).
	RecordPreviousValue(batch, source);
	// 5. Set source.[[Value]] to value, source.[[IsError]] to false and source.[[Version]] to NewVersion().
	source.Value = value;
	source.IsError = false;
	source.Version = NewVersion();
	// 6. If source is a derived, mark the value as assigned.
	if (isDerived(source)) source.Assigned = true;
	// 7. Perform MarkReactions(source, dirty, origin).
	MarkReactions(source, 'dirty', origin);
	// 8. If the runes flag is true, then
	if (agent.RunesFlag) {
		// a. Let run be the run record of the innermost UpdateReaction in progress, if any.
		const run = agent.CurrentRun;
		// b. If run is not null, and either run.[[Reaction]] is a derived, or ActiveEffect is not null, is not a
		//    branch or root effect and has the [[Status]] `clean`, append source to run.[[Writes]].
		const ae = agent.ActiveEffect;
		const recorded = ae !== null && ae.Kind !== 'branch' && ae.Kind !== 'root' && ae.Status === 'clean';
		if (run !== null && (isDerived(run.Reaction) || recorded)) run.Writes.push(source);
	}
	// 9. Return value.
	return value;
}

/** Whether a run of effect in progress owns source (MarkReactions step 1.a) */
function ownedByRunOf(effect, source) {
	for (let run = agent.CurrentRun; run !== null; run = run.Saved) {
		if (run.Reaction === effect && run.Owned.includes(source)) return true;
	}
	return false;
}

/** MarkReactions ( signal, status, origin ) (sec-markreactions); `source` is the source whose write performs the marking */
export function MarkReactions(signal, status, origin, source = signal) {
	// 1. For each reaction r of signal.[[Reactions]], do
	for (const r of signal.Reactions.slice()) {
		// a. If r is an effect, a run of r is in progress, and either r is ActiveEffect or, outside experimental async
		//    mode, the source whose write performs the marking is an owned source of that run, continue (whether the
		//    running effect must run again is decided at the end of its run, by ScheduleSelfInvalidation).
		//    (variant `mark-running-effect`: only for ActiveEffect in legacy mode, as the reference does)
		if (variants['mark-running-effect']) {
			if (agent.RunesFlag === false && r === agent.ActiveEffect) continue;
		} else if (isEffect(r) && isRunning(r) && (r === agent.ActiveEffect || ownedByRunOf(r, source))) continue;
		// b. If r is an eager effect, then (out of scope)
		if (isEffect(r) && r.Kind === 'eager') {
			if (r.Status !== 'dirty') r.Status = status;
			continue;
		}
		// c. Else, if r is a derived, then
		if (isDerived(r)) {
			// i. If r.[[Status]] is not dirty, set r.[[Status]] to status.
			if (r.Status !== 'dirty') r.Status = status;
			// ii. Perform MarkReactions(r, maybe-dirty, origin).
			MarkReactions(r, 'maybe-dirty', origin, source);
		}
		// d. Else, if r.[[Status]] is not dirty, then
		else if (r.Status !== 'dirty') {
			// i. If r is a block effect and EagerBlocks is not null, set r.[[Status]] to status and append r to
			//    EagerBlocks if it is not already in it.
			if (r.Kind === 'block' && agent.EagerBlocks !== null) {
				r.Status = status;
				if (!agent.EagerBlocks.includes(r)) agent.EagerBlocks.push(r);
			}
			// ii. If origin is user and TraversalUpdates is not null, then
			if (origin === 'user' && agent.TraversalUpdates !== null) {
				// 1. Set r.[[Status]] to status.
				r.Status = status;
				// 2. Append r to TraversalUpdates.
				agent.TraversalUpdates.push(r);
			}
			// iii. Else, perform ScheduleEffect(r, status).
			else {
				ScheduleEffect(r, status);
			}
		}
	}
}

/** ScheduleSelfInvalidation ( effect, writes ) (sec-scheduleselfinvalidation) */
export function ScheduleSelfInvalidation(effect, writes, run) {
	// 1. For each source s of writes, do
	for (const s of writes) {
		// a. If experimental async mode is off and s is an owned source of the run, continue.
		if (run.Owned.includes(s)) continue;
		// b. Perform ReachSelfInvalidation(effect, s, true).
		ReachSelfInvalidation(effect, s, true);
	}
	// 2. Return unused.
}

/** ReachSelfInvalidation ( effect, signal, direct ) (sec-reachselfinvalidation) */
export function ReachSelfInvalidation(effect, signal, direct) {
	// 1. For each reaction r of signal.[[Reactions]], do
	for (const r of signal.Reactions.slice()) {
		// a. If r is a derived, perform ReachSelfInvalidation(effect, r, false).
		if (isDerived(r)) ReachSelfInvalidation(effect, r, false);
		// b. Else, if r is effect, perform ScheduleEffect(effect, dirty if direct is true, maybe-dirty otherwise).
		else if (r === effect) ScheduleEffect(effect, direct ? 'dirty' : 'maybe-dirty');
	}
	// 2. Return unused.
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-deriveds

/** IsDirty ( reaction ) (sec-isdirty) */
export function IsDirty(reaction) {
	// 1. If reaction.[[Status]] is clean, return false.
	if (reaction.Status === 'clean') return false;
	// 2. If reaction is a derived with an assigned value, then (out of scope: writable deriveds)
	if (isDerived(reaction) && reaction.Assigned) {
		throw new Error('model: assigned deriveds are out of scope');
	}
	// 3. Else, if reaction.[[Status]] is dirty, return true.
	else if (reaction.Status === 'dirty') {
		return true;
	}
	// 4. Else,
	else {
		// a. For each (dep, version) of reaction.[[Deps]], in order, do
		for (const { signal: dep, version } of reaction.Deps) {
			// i. If dep is not already being checked, perform ? UpdateDerived(dep) (nothing happens if dep is a source).
			//    (model: no dependency is already being checked: no derived reads itself, see ExecuteDerived step 3)
			UpdateDerived(dep);
			// ii. If dep is not already being checked and dep.[[Version]] is not version, return true.
			if (dep.Version !== version) return true;
		}
	}
	// 5. If reaction is connected and step 4.a found no dependency that was already being checked, in this
	//    operation or in one that it performed, set reaction.[[Status]] to clean.
	if (isConnected(reaction)) reaction.Status = 'clean';
	// 6. Return false.
	return false;
}

/** UpdateDerived ( signal ) (sec-updatederived) */
export function UpdateDerived(signal) {
	// 1. If signal is not a derived, return unused.
	if (!isDerived(signal)) return;
	// 2. If ? IsDirty(signal) is false, return unused.
	if (IsDirty(signal) === false) return;
	// 3. Perform ? ExecuteDerived(signal).
	ExecuteDerived(signal);
	// 4. Return unused.
}

/** the stack of deriveds being evaluated (ExecuteDerived step 3) */
const derivedStack = [];

/** ExecuteDerived ( derived ) (sec-executederived) */
export function ExecuteDerived(derived) {
	// 1. Let owner be derived.[[Owner]].
	const owner = derived.Owner;
	// 2. If InTeardown is false, owner is not null, derived.[[HasRun]] is true, and owner has been destroyed or is
	//    inert, then
	if (agent.InTeardown === false && owner !== null && derived.HasRun && (owner.Destroyed || owner.Inert)) {
		// a. In development mode, emit a runtime warning with code `derived_inert`.
		//    (model: emitted in production mode too, as EvaluateDerived step 1.a of sec-evaluatederived says and as
		//    the reference does; see the report of Annex D.2)
		EmitWarning('derived_inert');
		// b. If derived is connected or has no dependencies, set derived.[[Status]] to clean. Otherwise, if
		//    derived.[[Status]] is not dirty, set it to maybe-dirty.
		//    (model: a disconnected derived is dirty here only after its abort signal was aborted (RemoveReaction
		//    step 2.b), and abort signals are out of scope)
		derived.Status = derived.Connected || derived.Deps.length === 0 ? 'clean' : 'maybe-dirty';
		// c. Return derived.[[Value]].
		return derived.Value;
	}
	// 3. If development mode is on and derived is already being evaluated, throw `derived_references_self`.
	//    (production mode)
	// 4. Let previousEffect be ActiveEffect. Set ActiveEffect to owner.
	const previousEffect = agent.ActiveEffect;
	agent.ActiveEffect = owner;
	derivedStack.push(derived);
	try {
		// 5. For each effect e of derived.[[OwnedEffects]], perform DestroyEffect(e). Set derived.[[OwnedEffects]]
		//    to a new empty List.
		for (const e of derived.OwnedEffects) DestroyEffect(e);
		derived.OwnedEffects = [];
		// 6. Let result be UpdateReaction(derived).
		return UpdateReaction(derived);
	} finally {
		derivedStack.pop();
		// 7. Set ActiveEffect to previousEffect.
		agent.ActiveEffect = previousEffect;
		// 8. Return result.
	}
}

/** SetDerivedValue ( derived, value, isError ) (sec-setderivedvalue) */
export function SetDerivedValue(derived, value, isError) {
	// 1. Clear the assigned-value mark of derived.
	derived.Assigned = false;
	// 2. If isError is true, or derived.[[IsError]] is true, or derived.[[Equals]](value, derived.[[Value]]) is
	//    false, then
	if (isError || derived.IsError || derived.Equals(value, derived.Value) === false) {
		// a. Set derived.[[Value]] to value.
		derived.Value = value;
		// b. Set derived.[[Version]] to NewVersion().
		derived.Version = NewVersion();
		// c. Set derived.[[IsError]] to isError.
		derived.IsError = isError;
	}
	// 3. Set derived.[[Status]] to clean if derived is connected or has no dependencies, maybe-dirty otherwise.
	derived.Status = derived.Connected || derived.Deps.length === 0 ? 'clean' : 'maybe-dirty';
	// 4. Set derived.[[HasRun]] to true.
	derived.HasRun = true;
}

/** SuspendOwnedEffects ( derived ) (sec-suspendownedeffects) */
export function SuspendOwnedEffects(derived) {
	// 1. For each effect e of derived.[[OwnedEffects]], in order, do
	for (const e of derived.OwnedEffects) {
		// a. If e.[[Teardown]] is null and no run of e requested an abort signal, continue.
		if (e.Teardown === null) continue;
		// b. If e.[[Teardown]] is not null, perform ? Call(e.[[Teardown]], undefined).
		if (e.Teardown !== null) {
			const previous = agent.ActiveReaction;
			agent.ActiveReaction = null; // "reads made by the call record no dependency"
			try {
				e.Teardown.call(undefined);
			} finally {
				agent.ActiveReaction = previous;
			}
		}
		// c. If a run of e requested an abort signal, abort it. (out of scope)
		// d. If e.[[Fn]] is not null, set e.[[Teardown]] to a function that does nothing, and mark e as suspended.
		if (e.Fn !== null) {
			e.Teardown = () => {};
			e.Suspended = true;
		}
		// e. For each (s, v) of e.[[Deps]], perform RemoveReaction(s, e).
		for (const { signal: s } of e.Deps) RemoveReaction(s, e);
		//    Then set e.[[Deps]] to a new empty List.
		e.Deps = [];
		// f. Perform DestroyEffectChildren(e).
		DestroyEffectChildren(e);
	}
	// 2. Return unused.
}

/** ResumeOwnedEffects ( derived ) (sec-resumeownedeffects) */
export function ResumeOwnedEffects(derived) {
	// 1. For each effect e of derived.[[OwnedEffects]], in order, do
	for (const e of derived.OwnedEffects) {
		// a. If e is marked as suspended, unmark it and perform ? RunEffect(e).
		if (e.Suspended) {
			e.Suspended = false;
			RunEffect(e);
		}
	}
	// 2. Return unused.
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-effects

/** CreateEffect ( kind, fn ) (sec-createeffect) */
export function CreateEffect(kind, fn) {
	// 1. Let parent be ActiveEffect.
	const parent = agent.ActiveEffect;
	// 2. Let effect be a new effect with ...
	const effect = {
		type: 'effect',
		id: ++id_counter,
		Kind: kind,
		Fn: fn,
		Deps: [],
		Status: 'dirty',
		Parent: parent,
		Children: [],
		Teardown: null,
		Inert: kind !== 'root' && parent !== null && parent.Inert === true,
		Destroyed: false,
		HasRun: false,
		Context: agent.ComponentContext,
		AbortController: null,
		Suspended: false
	};
	// (model) the effects that step 3.b.ii of FlushBatch goes through
	agent.Effects.push(effect);
	// 3. If ActiveReaction is a derived and kind is not root, append effect to ActiveReaction.[[OwnedEffects]].
	if (isDerived(agent.ActiveReaction) && kind !== 'root') agent.ActiveReaction.OwnedEffects.push(effect);
	// 4. If kind is user, then
	if (kind === 'user') {
		// a. If CollectedEffects is not null, append effect to CollectedEffects.
		if (agent.CollectedEffects !== null) agent.CollectedEffects.push(effect);
		// b. Else, perform ScheduleEffect(effect, dirty).
		else ScheduleEffect(effect, 'dirty');
	}
	// 5. Else, if fn is not null, then
	//    a. Let flushes be FlushCount.
	const flushes = agent.FlushCount;
	if (kind !== 'user' && fn !== null) {
		// b. Let result be Completion(RunEffect(effect)).
		try {
			RunEffect(effect);
		} catch (error) {
			// c. If result is an abrupt completion, perform ? DestroyEffect(effect) and return ? result.
			DestroyEffect(effect);
			throw error;
		}
	}
	// 6. If parent is not null, then
	if (parent !== null) {
		// a. Append effect to parent.[[Children]].
		parent.Children.push(effect);
		// b. If step 5 was performed, FlushCount is not flushes, and effect.[[Destroyed]] is false, then
		if (agent.FlushCount !== flushes && !effect.Destroyed && !variants['no-schedule-on-attach']) {
			// i. For effect and each descendant b of effect with no root effect on the path from effect to b, if it is a
			//    branch effect, set its [[Status]] to clean.
			const unmark = (b) => {
				if (b.Kind === 'branch') b.Status = 'clean';
				for (const c of b.Children) if (c.Kind !== 'root') unmark(c);
			};
			if (effect.Kind !== 'root') unmark(effect);
			// ii. For each descendant d of effect, in tree order, that is not a branch or root effect, has not been
			//     destroyed and whose [[Status]] is not clean, perform ScheduleEffect(d, d.[[Status]]).
			const visit = (e) => {
				for (const d of e.Children.slice()) {
					if (d.Kind !== 'branch' && d.Kind !== 'root' && !d.Destroyed && d.Status !== 'clean') ScheduleEffect(d, d.Status);
					visit(d);
				}
			};
			visit(effect);
		}
	}
	// 7. Return effect.
	return effect;
}

/** RunEffect ( effect ) (sec-runeffect) */
export function RunEffect(effect) {
	// 1. If effect.[[Destroyed]] is true, return unused.
	if (effect.Destroyed) return;
	// (variant `clean-before-teardown`: step 5 before step 2)
	if (variants['clean-before-teardown']) effect.Status = 'clean';
	// 2. Let previousEffect be ActiveEffect. Set ActiveEffect to effect.
	const previousEffect = agent.ActiveEffect;
	agent.ActiveEffect = effect;
	let result;
	try {
		// 3. If effect is a block effect, then for each child c of effect that is not a branch effect: if c is a root
		//    effect, set c.[[Parent]] to null and remove c from effect.[[Children]]; otherwise, perform ? DestroyEffect(c).
		if (effect.Kind === 'block') {
			for (const c of effect.Children.slice()) {
				if (c.Kind === 'root') {
					c.Parent = null;
					effect.Children.splice(effect.Children.indexOf(c), 1);
				} else if (c.Kind !== 'branch') DestroyEffect(c);
			}
		}
		//    If effect is not a block effect, perform ? DestroyEffectChildren(effect).
		else {
			DestroyEffectChildren(effect);
		}
		// 4. Perform ? RunTeardown(effect). Then, if effect.[[Destroyed]] is true (an error boundary that handled an
		//    exception of step 3 or 4 destroyed it), return unused.
		RunTeardown(effect);
		if (effect.Destroyed) return;
		// 5. Set effect.[[Status]] to clean. (Writes made by the teardowns of steps 3 and 4 are seen by this run; they do
		//    not make it run again.)
		if (!variants['clean-before-teardown']) effect.Status = 'clean';
		// 6. Let result be Completion(UpdateReaction(effect)).
		result = UpdateReaction(effect);
	} finally {
		// 7. Set ActiveEffect to previousEffect.
		agent.ActiveEffect = previousEffect;
	}
	// 8. If result is a normal completion, then
	//    a. Let teardown be result's value if IsCallable(result's value) is true, null otherwise.
	const teardown = typeof result === 'function' ? result : null;
	//    b. If effect.[[Destroyed]] is true (it was destroyed during the run) and teardown is not null, then set
	//       effect.[[Teardown]] to teardown and return ? RunTeardown(effect) (which sets effect.[[Teardown]] to null).
	if (effect.Destroyed && teardown !== null && !variants['drop-teardown-of-destroyed-run']) {
		effect.Teardown = teardown;
		try {
			RunTeardown(effect);
		} finally {
			effect.Teardown = null;
		}
	}
	//    c. Else, set effect.[[Teardown]] to teardown.
	else effect.Teardown = teardown;
	// 9. Return ? result.
}

/** UpdateReaction ( reaction ) (sec-updatereaction) */
export function UpdateReaction(reaction) {
	// 1. Save ActiveReaction, Untracking, the current component context and the current run record.
	const savedActiveReaction = agent.ActiveReaction;
	const savedUntracking = agent.Untracking;
	const savedContext = agent.ComponentContext;
	const savedRun = agent.CurrentRun;
	// 2. Let run be a new run record with [[Reaction]] reaction, [[Reads]] a new empty List, [[ReadVersions]] a new
	//    empty Map, [[Writes]] a new empty List, [[Owned]] a new empty List, [[Start]] WriteVersion. Make run the current run
	//    record.
	const run = { Reaction: reaction, Reads: [], ReadVersions: new Map(), Writes: [], Owned: [], Start: agent.WriteVersion, Saved: savedRun };
	agent.CurrentRun = run;
	// 3. Set ActiveReaction to null if reaction is a branch or root effect, reaction otherwise.
	agent.ActiveReaction =
		isEffect(reaction) && (reaction.Kind === 'branch' || reaction.Kind === 'root') ? null : reaction;
	// 4. Set Untracking to false. Set the current component context to reaction's [[Context]].
	agent.Untracking = false;
	agent.ComponentContext = reaction.Context ?? null;
	// 5. If a previous run of reaction requested an abort signal, abort it. (out of scope)
	let completion;
	try {
		// 6. Let completion be Completion(Call(reaction.[[Fn]], undefined)).
		let value;
		let threw = false;
		try {
			value = reaction.Fn.call(undefined);
		} catch (error) {
			threw = true;
			value = error;
		}
		// 7. If completion is a normal completion, then
		if (!threw) {
			// a. Set reaction.[[HasRun]] to true.
			reaction.HasRun = true;
			// b. Perform CommitDependencies(reaction, run, completion's value, false).
			CommitDependencies(reaction, run, value, false);
			//    If reaction is an effect, perform WeakenPreviousMarks(reaction, run).
			if (isEffect(reaction)) WeakenPreviousMarks(reaction, run);
			// c. If reaction is an effect, the runes flag is true, run.[[Reads]] is not empty, run.[[Writes]] is not
			//    empty, Untracking is false and reaction.[[Status]] is clean, perform
			//    ScheduleSelfInvalidation(reaction, run.[[Writes]]).
			if (
				isEffect(reaction) &&
				agent.RunesFlag &&
				run.Reads.length > 0 &&
				run.Writes.length > 0 &&
				agent.Untracking === false &&
				reaction.Status === 'clean'
			) {
				ScheduleSelfInvalidation(reaction, run.Writes, run);
			}
			// d. If reaction is an effect, the runes flag is true, reaction.[[Destroyed]] is false, reaction.[[Status]] is
			//    clean, and for some (dep, version) of reaction.[[Deps]], dep.[[Version]] is not version and
			//    ChangedByOthers(dep, run) is true, perform ScheduleEffect(reaction, dirty).
			if (
				isEffect(reaction) &&
				agent.RunesFlag &&
				!reaction.Destroyed &&
				reaction.Status === 'clean' &&
				reaction.Deps.some(({ signal, version }) => signal.Version !== version && ChangedByOthers(signal, run))
			) {
				ScheduleEffect(reaction, 'dirty');
			}
			// e. If reaction is an effect, the runes flag is true, reaction.[[Destroyed]] is false, reaction.[[Status]] is
			//    clean, and for some derived dep of reaction.[[Deps]], dep.[[Status]] is not clean and
			//    ChangedByOthers(dep, run) is true, perform ScheduleEffect(reaction, maybe-dirty).
			if (
				isEffect(reaction) &&
				agent.RunesFlag &&
				!reaction.Destroyed &&
				reaction.Status === 'clean' &&
				reaction.Deps.some(({ signal }) => isDerived(signal) && signal.Status !== 'clean' && ChangedByOthers(signal, run))
			) {
				ScheduleEffect(reaction, 'maybe-dirty');
			}
			// f. If the saved ActiveReaction is not null and is not reaction, append the elements of run.[[Writes]] to
			//    the [[Writes]] of the saved run record.
			if (savedActiveReaction !== null && savedActiveReaction !== reaction && savedRun !== null) {
				savedRun.Writes.push(...run.Writes);
			}
			completion = { normal: true, value };
		}
		// 8. Else,
		else {
			// a. Let error be completion's value.
			const error = value;
			// b. Let handled be Completion(HandleError(error)).
			let handled;
			try {
				handled = { normal: true, value: HandleError(error, reaction) };
			} catch (e) {
				handled = { normal: false, value: e };
			}
			// c. If handled is a normal completion, perform CommitDependencies(reaction, run, handled's value,
			//    handled's value is error); let completion be handled.
			if (handled.normal) {
				CommitDependencies(reaction, run, handled.value, handled.value === error);
			}
			// d. Else, perform CommitDependencies(reaction, run, error, true); let completion be handled.
			else {
				CommitDependencies(reaction, run, error, true);
			}
			// e. If reaction is an effect, perform WeakenPreviousMarks(reaction, run).
			if (isEffect(reaction)) WeakenPreviousMarks(reaction, run);
			completion = handled;
		}
	} finally {
		// 9. Restore the values saved in step 1.
		agent.ActiveReaction = savedActiveReaction;
		agent.Untracking = savedUntracking;
		agent.ComponentContext = savedContext;
		agent.CurrentRun = savedRun;
	}
	// 10. Return ? completion.
	if (!completion.normal) throw completion.value;
	return completion.value;
}

/** ChangedByOthers ( signal, run ) (sec-changedbyothers); the model has no experimental async mode */
export function ChangedByOthers(signal, run) {
	// 1. If signal is a source, or a derived with an assigned value, then
	if (isSource(signal) || signal.Assigned) {
		// a. If signal.[[Version]] is not greater than run.[[Start]], return false.
		// b. If experimental async mode is off and signal is an element of run.[[Owned]], return false.
		// c. Return true.
		return signal.Version > run.Start && !run.Owned.includes(signal);
	}
	// 2. For each (dep, version) of signal.[[Deps]] for which no ChangedByOthers operation is in progress, if
	//    ChangedByOthers(dep, run) is true, return true. (model: no derived depends on itself, see IsDirty step 4.a)
	// 3. Return false.
	return signal.Deps.some((d) => ChangedByOthers(d.signal, run));
}

/** WeakenPreviousMarks ( effect, run ) (sec-weakenpreviousmarks) */
export function WeakenPreviousMarks(effect, run) {
	if (variants['mark-running-effect']) return;
	// 1. For each s of run.[[Reads]], if s is a source, or a derived with an assigned value, and s.[[Version]] >
	//    run.[[Start]], return unused.
	for (const s of run.Reads) if ((isSource(s) || s.Assigned) && s.Version > run.Start) return;
	// 2. If effect.[[Status]] is dirty, set effect.[[Status]] to maybe-dirty.
	if (effect.Status === 'dirty') effect.Status = 'maybe-dirty';
	// 3. If CurrentBatch is not null and CurrentBatch.[[Unprocessed]] has a pair for effect, set the status of the pair to
	//    maybe-dirty.
	const pair = agent.CurrentBatch?.Unprocessed.find((p) => p.effect === effect);
	if (pair !== undefined) pair.status = 'maybe-dirty';
	// 4. Return unused.
}

/** CommitDependencies ( reaction, run, value, isError ) (sec-commitdependencies) */
export function CommitDependencies(reaction, run, value, isError) {
	// 1. If reaction is an effect that was destroyed during the run, then
	//    a. If the run requested an abort signal, abort it. (out of scope)
	//    b. Return unused.
	if (isEffect(reaction) && reaction.Destroyed) return;
	// 2. Let old be the signals of reaction.[[Deps]].
	const old = reaction.Deps.map((d) => d.signal);
	// 3. Set reaction.[[Deps]] to the List of (s, v) for each s of run.[[Reads]], in order, where v is
	//    run.[[ReadVersions]][s] if reaction is an effect and run.[[ReadVersions]] has an entry for s, and
	//    s.[[Version]] otherwise.
	reaction.Deps = run.Reads.map((s) => ({
		signal: s,
		version: variants['versions-at-commit'] || isDerived(reaction) ? s.Version : (run.ReadVersions.get(s) ?? s.Version)
	}));
	// 4. If reaction is connected, then
	if (isConnected(reaction)) {
		// a. For each s of run.[[Reads]] that is not in old, append reaction to s.[[Reactions]].
		for (const s of run.Reads) if (!old.includes(s)) s.Reactions.push(reaction);
		// b. For each s of old that is not in run.[[Reads]], perform RemoveReaction(s, reaction).
		for (const s of old) if (!run.Reads.includes(s)) RemoveReaction(s, reaction);
	}
	// 5. If reaction is a derived, perform SetDerivedValue(reaction, value, isError).
	if (isDerived(reaction)) SetDerivedValue(reaction, value, isError);
}

/** RemoveReaction ( signal, reaction ) (sec-removereaction) */
export function RemoveReaction(signal, reaction) {
	// 1. Remove reaction from signal.[[Reactions]].
	const i = signal.Reactions.indexOf(reaction);
	if (i !== -1) signal.Reactions.splice(i, 1);
	// 2. If signal is a derived, signal.[[Reactions]] is now empty, and signal is not among the [[Reads]] of any run
	//    record in progress (the current run record and those of the enclosing UpdateReaction operations), then
	let read = false;
	if (variants['innermost-run-disconnect']) {
		const activeRun = agent.ActiveReaction === null ? null : runOf(agent.ActiveReaction);
		read = activeRun !== null && activeRun.Reads.includes(signal);
	} else {
		for (let run = agent.CurrentRun; run !== null; run = run.Saved) if (run.Reads.includes(signal)) read = true;
	}
	if (isDerived(signal) && signal.Reactions.length === 0 && !read) {
		// a. Set signal.[[Connected]] to false.
		signal.Connected = false;
		// b. If a run of signal requested an abort signal, abort it and set signal.[[Status]] to dirty. (out of scope)
		// c. Otherwise, if signal.[[HasRun]] is true, set signal.[[Status]] to maybe-dirty if it has dependencies,
		//    clean otherwise.
		if (signal.HasRun) signal.Status = signal.Deps.length > 0 ? 'maybe-dirty' : 'clean';
		// d. Perform ? SuspendOwnedEffects(signal).
		SuspendOwnedEffects(signal);
		// e. For each (dep, version) of signal.[[Deps]], perform ? RemoveReaction(dep, signal).
		for (const { signal: dep } of signal.Deps) RemoveReaction(dep, signal);
	}
}

/** RunTeardown ( effect ) (sec-runteardown) */
export function RunTeardown(effect) {
	// 1. Let teardown be effect.[[Teardown]].
	const teardown = effect.Teardown;
	// 2. If teardown is null, return unused.
	if (teardown === null) return;
	// 3. Set effect.[[Teardown]] to null. (variant `keep-teardown-after-call`: not done)
	if (!variants['keep-teardown-after-call']) effect.Teardown = null;
	// 4. Save InTeardown and ActiveReaction. Set InTeardown to true and ActiveReaction to null.
	//    (proposed: save TeardownView as well, see TeardownValue step 1)
	const savedInTeardown = agent.InTeardown;
	const savedActiveReaction = agent.ActiveReaction;
	const savedTeardownView = agent.TeardownView;
	agent.InTeardown = true;
	agent.ActiveReaction = null;
	let completion;
	try {
		// 5. Let completion be Completion(Call(teardown, null)).
		teardown.call(null);
		completion = null;
	} catch (error) {
		completion = { error };
	} finally {
		// 6. Restore InTeardown and ActiveReaction. (proposed: and TeardownView)
		agent.InTeardown = savedInTeardown;
		agent.ActiveReaction = savedActiveReaction;
		agent.TeardownView = savedTeardownView;
	}
	// 7. If completion is an abrupt completion, perform ? InvokeErrorBoundary(completion's value, effect.[[Parent]]).
	if (completion !== null) InvokeErrorBoundary(completion.error, effect.Parent);
	// 8. Return unused.
}

/** The "empty" result of TeardownValue */
const EMPTY = Symbol('empty');

/** A teardown view (sec-teardown-view): entries for sources, and the cached deriveds. */
function NewTeardownView(previous, inherited) {
	const view = { Entries: new Map(), Cache: new Map() };
	if (inherited !== null) for (const [k, v] of inherited.Entries) view.Entries.set(k, v);
	for (const [k, v] of previous) view.Entries.set(k, v);
	return view;
}

/** TeardownWrite ( source ) (sec-teardownwrite) */
export function TeardownWrite(source) {
	// 1. For TeardownView and each teardown view saved by an enclosing FlushBatch, remove the entry for source, if
	//    any, and clear the cached deriveds of the view.
	for (const view of [agent.TeardownView, ...agent.SavedTeardownViews]) {
		if (view === null) continue;
		view.Entries.delete(source);
		view.Cache.clear();
	}
	// 2. Return unused.
}

/** The value of dep as the teardown view holds it, as a { Value, Version, IsError } record */
function ViewRecord(dep) {
	const held = TeardownValue(dep);
	if (held !== EMPTY) return held;
	return { Value: dep.Value, Version: dep.Version, IsError: dep.IsError };
}


/** TeardownValue ( signal ) (sec-teardownvalue) */
export function TeardownValue(signal) {
	// 1. If TeardownView is null, return empty.
	//    (proposed: if TeardownView is null, set it to a new teardown view with no entries, which RunTeardown
	//    discards when the teardown returns: outside a flush, a teardown reverts no write, but the deriveds that it
	//    evaluates are not stored in the derived either; see the report of Annex D.2)
	if (agent.TeardownView === null) agent.TeardownView = NewTeardownView(new Map(), null);
	const view = agent.TeardownView;
	// 2. If signal is a source and TeardownView has an entry for signal, return that entry.
	if (isSource(signal) && view.Entries.has(signal)) return view.Entries.get(signal);
	// 3. If signal is a derived, then
	if (isDerived(signal)) {
		// a. If TeardownView has a cached value for signal, return it.
		if (view.Cache.has(signal)) return view.Cache.get(signal);
		let held;
		// b. If none of signal's dependencies has a different value in TeardownView than the one signal last read,
		//    let held be signal's current value.
		//    (model: "has a different value" is decided by versions; a derived that never ran has read nothing and
		//    is evaluated by step c, since it has no current value)
		if (signal.HasRun && signal.Deps.every(({ signal: dep, version }) => ViewRecord(dep).Version === version)) {
			held = { Value: signal.Value, Version: signal.Version, IsError: signal.IsError };
		}
		// c. Otherwise, evaluate signal's function with Get reading through the teardown view, without storing the
		//    result in signal; let held be the result (a value or an error value).
		else {
			// (model: the version of held is decided as the reference does, `teardown_view` in runtime.js: the
			// greatest of the versions, in the view, of the signals that the evaluation read (outside `untrack`),
			// except that a value equal to signal's current value keeps signal's version when that version is
			// less than this greatest version. See the report of Annex D.2.)
			const savedActiveReaction = agent.ActiveReaction;
			const savedActiveEffect = agent.ActiveEffect;
			const savedUntracking = agent.Untracking;
			const savedViewReads = agent.ViewReads;
			agent.ActiveReaction = null;
			agent.ActiveEffect = signal.Owner;
			agent.Untracking = false;
			const reads = (agent.ViewReads = []);
			let value;
			let isError = false;
			try {
				value = signal.Fn.call(undefined);
			} catch (error) {
				value = error;
				isError = true;
			} finally {
				agent.ActiveReaction = savedActiveReaction;
				agent.ActiveEffect = savedActiveEffect;
				agent.Untracking = savedUntracking;
				agent.ViewReads = savedViewReads;
			}
			const version = Math.max(0, ...reads);
			const keep =
				!isError && signal.HasRun && !signal.IsError && signal.Version < version && signal.Equals(value, signal.Value);
			held = { Value: value, Version: keep ? signal.Version : version, IsError: isError };
		}
		// d. Cache held for signal in TeardownView and return it.
		view.Cache.set(signal, held);
		return held;
	}
	// 4. Return empty.
	return EMPTY;
}

/** DestroyEffect ( effect ) (sec-destroyeffect) */
export function DestroyEffect(effect) {
	// 1. Remove the DOM nodes owned by effect, if any. (no DOM in the model)
	// 2. Perform ? DestroyEffectChildren(effect).
	DestroyEffectChildren(effect);
	// 3. For each (s, v) of effect.[[Deps]], perform ? RemoveReaction(s, effect).
	for (const { signal: s } of effect.Deps) RemoveReaction(s, effect);
	// 4. Stop the transitions of effect. (no transitions in the model)
	// 5. Perform ? RunTeardown(effect).
	RunTeardown(effect);
	// 6. Set effect.[[Destroyed]] to true. Remove effect from its parent's [[Children]].
	effect.Destroyed = true;
	if (effect.Parent !== null) {
		const i = effect.Parent.Children.indexOf(effect);
		if (i !== -1) effect.Parent.Children.splice(i, 1);
	}
	// 7. Return unused.
}

/** DestroyEffectChildren ( effect ) (sec-destroyeffectchildren) */
export function DestroyEffectChildren(effect) {
	// 1. Let children be effect.[[Children]]. Set effect.[[Children]] to a new empty List.
	const children = effect.Children;
	effect.Children = [];
	// 2. For each child c of children, in order, do
	for (const c of children) {
		// a. If a run of c requested an abort signal, abort it. (out of scope)
		// b. If c is a root effect, set c.[[Parent]] to null (it becomes independent).
		if (c.Kind === 'root') c.Parent = null;
		// c. Else, perform ? DestroyEffect(c).
		else DestroyEffect(c);
	}
	// 3. Return unused.
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-errors (no error boundaries exist in the model)

/** HandleError ( error ) (sec-handleerror) */
export function HandleError(error, reaction) {
	// 1. Let effect be ActiveEffect (for a derived, its owner).
	const effect = isDerived(reaction) ? reaction.Owner : agent.ActiveEffect;
	// 2. If effect is null, return error.
	if (effect === null) return error;
	// 3. If effect has not completed its first run and effect is not a user effect, throw error.
	if (!effect.HasRun && effect.Kind !== 'user') throw error;
	// 4. Perform ? InvokeErrorBoundary(error, effect).
	InvokeErrorBoundary(error, effect);
	// 5. Return undefined.
	return undefined;
}

/** InvokeErrorBoundary ( error, effect ) (sec-invokeerrorboundary) */
export function InvokeErrorBoundary(error, effect) {
	// 1. If effect is not null and effect has been destroyed, return unused.
	if (effect !== null && effect.Destroyed) return;
	// 2. Repeat, while effect is not null: (the model has no error boundaries) set effect to effect.[[Parent]].
	// 3. Throw error.
	throw error;
}

// ---------------------------------------------------------------------------------------------------------------
// sec-reactivity-scheduling

/** EnsureBatch ( ) (sec-ensurebatch) */
export function EnsureBatch() {
	// 1. If CurrentBatch is null, then
	if (agent.CurrentBatch === null) {
		// a. Let batch be a new batch with empty [[Scheduled]], [[Unprocessed]], [[Previous]], [[Skipped]] and
		//    [[CommitActions]], [[Started]] false and [[Settled]] null.
		const batch = {
			Scheduled: [],
			Unprocessed: [],
			Previous: new Map(),
			Skipped: [],
			CommitActions: [],
			Started: false,
			Settled: null
		};
		// b. Set CurrentBatch to batch.
		agent.CurrentBatch = batch;
		// c. If ProcessingBatch is null and IsFlushingSync is false, then
		if (agent.ProcessingBatch === null && agent.IsFlushingSync === false) {
			// i. Queue a microtask that performs: if batch.[[Started]] is false, FlushBatch(batch).
			queueMicrotask(() => {
				if (batch.Started === false) MicrotaskFlush(batch);
			});
		}
	}
	// 2. Return CurrentBatch.
	return agent.CurrentBatch;
}

/** The microtask flush (sec-microtask-flush); an exception is reported like an uncaught exception would be. */
export let onUncaughtError = (error) => {
	throw error;
};
export function setUncaughtErrorHandler(fn) {
	onUncaughtError = fn;
}
function MicrotaskFlush(batch) {
	try {
		FlushBatch(batch);
	} catch (error) {
		onUncaughtError(error);
	}
}

/** RecordPreviousValue ( batch, source ) (sec-recordpreviousvalue) */
export function RecordPreviousValue(batch, source) {
	// (proposed order: step 2 first, then step 1. The value from before the batch's first write is recorded also
	// when that write is made by a teardown, as the reference's `Batch#capture` does; see the report of Annex D.2)
	// 2. If batch.[[Previous]] has no entry for source and source has a value (it is not uninitialized), set
	//    batch.[[Previous]][source] to source's value, version and error flag.
	if (!batch.Previous.has(source) && source.Value !== UNINITIALIZED) {
		batch.Previous.set(source, { Value: source.Value, Version: source.Version, IsError: source.IsError });
	}
	// 1. If InTeardown is true, perform TeardownWrite(source) and return.
	if (agent.InTeardown === true) {
		TeardownWrite(source);
		return;
	}
	// 3. If TeardownView is not null and batch.[[Previous]] has an entry for source, set TeardownView's entry for
	//    source to it and clear the cached deriveds of TeardownView.
	if (agent.TeardownView !== null && batch.Previous.has(source)) {
		agent.TeardownView.Entries.set(source, batch.Previous.get(source));
		agent.TeardownView.Cache.clear();
	}
}

/** ScheduleEffect ( effect [ , status ] ) (sec-scheduleeffect) */
export function ScheduleEffect(effect, status) {
	// (for ProcessBatch step 5.a.ii)
	agent.LastScheduledEffect = effect;
	// 1. If status is not present, set status to dirty.
	if (status === undefined) status = 'dirty';
	// 2. Let batch be EnsureBatch().
	const batch = EnsureBatch();
	// 3. If ViewBatch is not null, ViewBatch is not batch, and effect is not ActiveReaction, then
	if (agent.ViewBatch !== null && agent.ViewBatch !== batch && effect !== agent.ActiveReaction) {
		// a. If effect is running, let pending be status; otherwise let pending be maybe-dirty.
		const pending = isRunning(effect) ? status : 'maybe-dirty';
		// b. If batch.[[Unprocessed]] has a pair for effect, set its status to pending unless it is dirty;
		//    otherwise append (effect, pending) to batch.[[Unprocessed]].
		const pair = batch.Unprocessed.find((p) => p.effect === effect);
		if (pair !== undefined) {
			if (pair.status !== 'dirty') pair.status = pending;
		} else {
			batch.Unprocessed.push({ effect, status: pending });
		}
		// c. Return unused. (effect.[[Status]] is not changed.)
		return;
	}
	// 4. If ProcessingBatch is not batch and ActiveReaction is null, set status to maybe-dirty.
	if (agent.ProcessingBatch !== batch && agent.ActiveReaction === null) status = 'maybe-dirty';
	// 5. If effect.[[Status]] is not dirty, set effect.[[Status]] to status.
	if (effect.Status !== 'dirty') effect.Status = status;
	// 6. Append effect to batch.[[Scheduled]].
	batch.Scheduled.push(effect);
}

/** FlushBatch ( batch ) (sec-flushbatch) */
export function FlushBatch(batch) {
	// 1. Let previousView be TeardownView. Set TeardownView to a new teardown view initialized from
	//    batch.[[Previous]] (and inheriting the entries of previousView).
	const previousView = agent.TeardownView;
	if (previousView !== null) agent.SavedTeardownViews.push(previousView);
	agent.TeardownView = NewTeardownView(batch.Previous, previousView);
	// (model) the branch and root effects marked by the ResolveRoots operations of this FlushBatch, for step 3.b.i
	const savedMarked = agent.Marked;
	const marked = (agent.Marked = []);
	try {
		// 2. Set FlushCount to FlushCount + 1. Let next be batch.
		agent.FlushCount++;
		agent.FlushDepth++;
		let next = batch;
		// 3. Repeat, while next is not null,
		while (next !== null) {
			// a. Let result be Completion(ProcessBatch(next)).
			// c. Set next to result's value.
			next = ProcessBatch(next);
		}
	} catch (error) {
		// b. If result is an abrupt completion, then
		//    i. Set the [[Status]] of every branch or root effect that a ResolveRoots operation of a batch processed by this
		//       FlushBatch marked, and that has not been destroyed, to clean.
		for (const a of marked) if (!a.Destroyed) a.Status = 'clean';
		//    ii. Set the [[Status]] of every other effect that is dirty, has not been destroyed and whose function has run
		//        (normally or not) to maybe-dirty. (model: an effect whose run read nothing is never dirty again)
		for (const e of agent.Effects) {
			if (e.Kind === 'branch' || e.Kind === 'root') continue;
			if (e.Status === 'dirty' && !e.Destroyed && e.Deps.length > 0) e.Status = 'maybe-dirty';
		}
		//    iii. Perform step 4 (the finally clause) and return ? result.
		throw error;
	} finally {
		agent.Marked = savedMarked;
		// 4. If no other FlushBatch is in progress, set the flush round counter to 0 (the rounds of a nested flush count
		//    towards the limit of the enclosing one). Set TeardownView to previousView. Set CurrentBatch,
		//    ProcessingBatch, ViewBatch, CollectedEffects, TraversalUpdates and EagerBlocks to null.
		agent.FlushDepth--;
		if (agent.FlushDepth === 0 || variants['reset-rounds-in-nested-flush']) agent.FlushRoundCounter = 0;
		agent.LastScheduledEffect = null;
		if (previousView !== null) agent.SavedTeardownViews.pop();
		agent.TeardownView = previousView;
		agent.CurrentBatch = null;
		agent.ProcessingBatch = null;
		agent.ViewBatch = null;
		agent.CollectedEffects = null;
		agent.TraversalUpdates = null;
		agent.EagerBlocks = null;
	}
	// 5. Return unused.
}

/** ProcessBatch ( batch ) (sec-processbatch) */
export function ProcessBatch(batch) {
	// 1. Set CurrentBatch, ProcessingBatch and ViewBatch to batch. Set batch.[[Started]] to true.
	agent.CurrentBatch = batch;
	agent.ProcessingBatch = batch;
	agent.ViewBatch = batch;
	batch.Started = true;
	// 1'. (proposed) If TeardownView is not null, clear its cached deriveds. (The reference clears them whenever
	//     it starts processing a batch, `#process_step` in batch.js.)
	if (agent.TeardownView !== null) agent.TeardownView.Cache.clear();
	// 2. For each (e, s) of batch.[[Unprocessed]], in order, do
	for (const { effect: e, status: s } of batch.Unprocessed) {
		// a. If e.[[Status]] is not dirty, set e.[[Status]] to s.
		if (e.Status !== 'dirty') e.Status = s;
		// b. Append e to batch.[[Scheduled]].
		batch.Scheduled.push(e);
	}
	// 3. Set batch.[[Unprocessed]] to a new empty List.
	batch.Unprocessed = [];
	// 4. Let effects be a new empty List. Set CollectedEffects to effects. Set TraversalUpdates to a new empty List.
	//    (proposed: "Let updates be a new empty List. Set TraversalUpdates to updates.", so that step 6 reads the
	//    List of this ProcessBatch even if a nested Flush, `flushSync()` called by an effect of the traversal, set
	//    TraversalUpdates to null; the reference keeps it in a local variable of `#process_step`)
	let effects = [];
	agent.CollectedEffects = effects;
	const updatesList = [];
	agent.TraversalUpdates = updatesList;
	// 5. Repeat, while batch.[[Scheduled]] is not empty,
	while (batch.Scheduled.length > 0) {
		// a. Set the flush round counter to the counter + 1. If the counter before the increment was greater than
		//    the implementation's round limit, then
		const before = agent.FlushRoundCounter;
		agent.FlushRoundCounter = before + 1;
		if (before > ROUND_LIMIT) {
			// i. Let error be a new runtime error with code `effect_update_depth_exceeded`.
			const error = new SvelteRuntimeError('effect_update_depth_exceeded');
			// ii. If the counter before the increment was greater than the implementation's hard limit, throw error.
			if (before > HARD_ROUND_LIMIT) throw error;
			// iii. Perform ? InvokeErrorBoundary(error, the effect most recently scheduled).
			InvokeErrorBoundary(error, agent.LastScheduledEffect);
		}
		// b. Let roots and nested be the two Lists that ResolveRoots(batch) returns.
		const { roots, nested } = ResolveRoots(batch);
		// c. For each root of roots, perform ? TraverseEffectTree(root, effects, batch).
		for (const root of roots) TraverseEffectTree(root, effects, batch);
		//    Then, for each root effect r of nested, in order, if r has not been destroyed and r.[[Status]] is not clean,
		//    perform ? TraverseEffectTree(r, effects, batch).
		for (const r of nested) {
			if (!r.Destroyed && r.Status !== 'clean') TraverseEffectTree(r, effects, batch);
		}
		// d. If batch.[[Scheduled]] is not empty, then set batch.[[Scheduled]] to the concatenation of
		//    batch.[[Scheduled]] and effects, and empty effects.
		if (batch.Scheduled.length > 0) {
			batch.Scheduled = batch.Scheduled.concat(effects);
			effects.length = 0;
		}
	}
	// 6. If CurrentBatch is batch, set CurrentBatch to null (a batch created by a write after a nested flush stays
	//    current, and is processed next). Set CollectedEffects to null. Set TraversalUpdates to null.
	if (variants['drop-nested-batch'] || agent.CurrentBatch === batch) agent.CurrentBatch = null;
	agent.CollectedEffects = null;
	const updates = updatesList;
	agent.TraversalUpdates = null;
	// 7. If updates is not empty, then
	if (updates.length > 0) {
		// a. Perform EnsureBatch().
		EnsureBatch();
		// b. For each effect e of updates whose [[Status]] is not clean, perform ScheduleEffect(e, maybe-dirty).
		for (const e of updates) if (e.Status !== 'clean') ScheduleEffect(e, 'maybe-dirty');
	}
	// 8. Perform each step of batch.[[CommitActions]], in order, and empty the list. (no blocks in the model)
	for (const action of batch.CommitActions) action();
	batch.CommitActions = [];
	// 9. Perform ? RunUserEffects(effects).
	RunUserEffects(effects);
	// 10. If batch.[[Settled]] is not null, resolve its promise with undefined. (not used by the model)
	// 11. Let next be CurrentBatch.
	const next = agent.CurrentBatch;
	// 12. If next is not null and TeardownView is not null, then for each source s that has an entry in
	//     TeardownView, if next.[[Previous]] has no entry for s or that entry's version differs from the version of
	//     TeardownView's entry, remove the entry for s from TeardownView.
	if (next !== null && agent.TeardownView !== null) {
		for (const [s, entry] of [...agent.TeardownView.Entries]) {
			const p = next.Previous.get(s);
			if (p === undefined || p.Version !== entry.Version) agent.TeardownView.Entries.delete(s);
		}
	}
	// 13. Return next.
	return next;
}

/** ResolveRoots ( batch ) (sec-resolveroots) */
export function ResolveRoots(batch) {
	// 1. Let roots and nested be new empty Lists.
	const roots = [];
	const nested = [];
	// 2. For each effect e of batch.[[Scheduled]], in order, do
	for (const e of batch.Scheduled) {
		// a. If e is destroyed or e.[[Status]] is clean, continue.
		if (e.Destroyed || e.Status === 'clean') continue;
		// b. Let a be e. Let covered be false.
		let a = e;
		let covered = false;
		// c. Repeat, while a.[[Parent]] is not null,
		while (a.Parent !== null) {
			// i. Set a to a.[[Parent]].
			a = a.Parent;
			// ii. If a is a branch or root effect, then
			if (a.Kind === 'branch' || a.Kind === 'root') {
				// 1. If a.[[Status]] is not clean, set covered to true and exit this loop.
				if (a.Status !== 'clean') {
					covered = true;
					break;
				}
				// 2. Set a.[[Status]] to dirty.
				a.Status = 'dirty';
				agent.Marked.push(a);
				// 3. If a is a root effect and a.[[Parent]] is not null, append a to nested.
				if (a.Kind === 'root' && a.Parent !== null) nested.push(a);
			}
		}
		// d. If covered is false, append a to roots.
		if (!covered) roots.push(a);
	}
	// 3. Set batch.[[Scheduled]] to a new empty List.
	batch.Scheduled = [];
	// 4. Return roots and nested.
	return { roots, nested };
}

/** TraverseEffectTree ( root, effects, batch ) (sec-traverseeffecttree) */
export function TraverseEffectTree(root, effects, batch) {
	// 1. Set root.[[Status]] to clean.
	root.Status = 'clean';
	// 2. For each effect e that is a descendant of root, in tree order, do
	const visitChildren = (parent) => {
		// (the children of parent are re-read after each visited child, so that "the children visited after e are
		// its children as they are after step e")
		let i = 0;
		while (i < parent.Children.length) {
			const e = parent.Children[i];
			visit(e);
			const j = parent.Children.indexOf(e);
			i = j === -1 ? i : j + 1;
		}
	};
	const visit = (e) => {
		// a. If e is a branch or root effect and e.[[Status]] is clean, skip e and its descendants.
		if ((e.Kind === 'branch' || e.Kind === 'root') && e.Status === 'clean') return;
		// b. If e is inert, is an eager effect, or is a branch effect in batch.[[Skipped]], skip e and its
		//    descendants.
		if (e.Inert || e.Kind === 'eager' || (e.Kind === 'branch' && batch.Skipped.includes(e))) return;
		// c. If e is a branch or root effect, set e.[[Status]] to clean and continue (its children are visited).
		if (e.Kind === 'branch' || e.Kind === 'root') {
			e.Status = 'clean';
		}
		// d. If e is a user effect that is not in effects, append e to effects.
		else if (e.Kind === 'user') {
			if (variants['collect-twice'] || !effects.includes(e)) effects.push(e);
		}
		// e. Else (a block, render or pre effect) that is not an action update effect that has already run, if ? IsDirty(e)
		//    is true, perform ? RunEffect(e). If this makes a block effect select a branch b that is in batch.[[Skipped]],
		//    perform UnskipBranch(batch, b). (The blocks of the model select no branches.)
		else if (IsDirty(e) === true) {
			RunEffect(e);
		}
		// f. The children visited after e are its children as they are after step e.
		visitChildren(e);
	};
	visitChildren(root);
}

/** RunUserEffects ( effects ) (sec-runusereffects) */
export function RunUserEffects(effects) {
	// 1. For each effect e of effects, in order, do
	for (const e of effects) {
		// a. If e is destroyed or inert, continue.
		if (e.Destroyed || e.Inert) continue;
		// b. If CurrentBatch is not null and e is skipped by CurrentBatch, continue. (no branches in the model)
		// c. If e is inside an error boundary that is pending, defer e. (no boundaries in the model)
		// d. If ? IsDirty(e) is true, then
		if (IsDirty(e) === true) {
			// i. Set EagerBlocks to a new empty List.
			agent.EagerBlocks = [];
			// ii. Perform ? RunEffect(e).
			RunEffect(e);
			// iii. Perform ? RunEagerBlocks().
			RunEagerBlocks();
			// iv. Set EagerBlocks to null.
			agent.EagerBlocks = null;
		}
	}
	// 2. Return unused.
}

/** RunEagerBlocks ( ) (sec-runeagerblocks) — block effects do not exist in the model, so EagerBlocks stays empty */
export function RunEagerBlocks() {
	// 1. For each block effect b of EagerBlocks, in order ... (no block effects)
	// 2. Set EagerBlocks to a new empty List.
	agent.EagerBlocks = [];
}

/** Flush ( [ fn ] ) (sec-flush) */
export function Flush(fn) {
	// 1. Let previous be IsFlushingSync. If ViewBatch is CurrentBatch, let previousView be null; otherwise let
	//    previousView be ViewBatch. Set IsFlushingSync to true.
	const previous = agent.IsFlushingSync;
	//     (A `flushSync()` called by a user effect does not end the commit that runs the effect: writes that follow it
	//     still defer the effects they invalidate to the next batch, as reactivity.effect.invalidated-during-user-effects
	//     requires. The reference restores `view_batch` in the same way, `flushSync` in batch.js.)
	const previousView = agent.ViewBatch === agent.CurrentBatch ? null : agent.ViewBatch;
	agent.IsFlushingSync = true;
	try {
		// 2. Let result be undefined.
		let result = undefined;
		// 3. If fn is present and ToBoolean(fn) is true, then
		if (fn) {
			// a. Perform ? Flush().
			Flush();
			// b. Set result to ? Call(fn, undefined).
			result = fn.call(undefined);
		}
		// 4. Repeat,
		while (true) {
			// a. Run the internal tasks that the runtime queued for the microtask flush. (none in the model)
			// b. If CurrentBatch is null, go to step 5.
			if (agent.CurrentBatch === null) break;
			// c. Perform ? FlushBatch(CurrentBatch).
			FlushBatch(agent.CurrentBatch);
		}
		// 6. Return result.
		return result;
	} finally {
		// 5. Set IsFlushingSync to previous and ViewBatch to previousView.
		agent.IsFlushingSync = previous;
		agent.ViewBatch = previousView;
	}
}

// ---------------------------------------------------------------------------------------------------------------
// Rune-level operations (spec/05-derived-effects)

/** ValidateEffectCreation ( rune ) (sec-validateeffectcreation) */
export function ValidateEffectCreation(rune) {
	// 1. If the current effect is null, then
	if (agent.ActiveEffect === null) {
		// a. If the active reaction is null, throw a runtime error with code effect_orphan.
		if (agent.ActiveReaction === null) ThrowRuntimeError('effect_orphan');
		// b. Throw a runtime error with code effect_in_unowned_derived.
		ThrowRuntimeError('effect_in_unowned_derived');
	}
	// 2. If a teardown function is being called, throw a runtime error with code effect_in_teardown.
	if (agent.InTeardown) ThrowRuntimeError('effect_in_teardown');
	// 3. Return unused.
}

/** CreateUserEffect ( fn ) (sec-createusereffect) */
export function CreateUserEffect(fn) {
	// 1. Perform ? ValidateEffectCreation("$effect").
	ValidateEffectCreation('$effect');
	// 2. Let ctx be CurrentComponentContext().
	// 3. (deferral of a component's top-level effects: the model has no components)
	// 4. Let e be CreateEffect(user, fn), a child of the current effect.
	// 5. If a flush is in progress, add e to the user effects collected by that flush; otherwise ScheduleEffect(e).
	//    (model: performed by step 4 of CreateEffect; performing it again would schedule the effect twice)
	CreateEffect('user', fn);
	// 6. Return unused.
}

/** CreatePreEffect ( fn ) (sec-createpreeffect) */
export function CreatePreEffect(fn) {
	// 1. Perform ? ValidateEffectCreation("$effect.pre").
	ValidateEffectCreation('$effect.pre');
	// 2. Let e be CreateEffect(pre, fn), a child of the current effect.
	// 3. Perform UpdateEffect(e). (model: CreateEffect step 5 already ran it; see the report of Annex D.2)
	CreateEffect('pre', fn);
	// 4. Return unused.
}

/** CreateEffectRoot ( fn ) (sec-createeffectroot) */
export function CreateEffectRoot(fn) {
	// 6. Ensure that a flush is scheduled, so that user effects created by fn run.
	//    (model: performed first, as EnsureBatch(), which is what the reference does)
	EnsureBatch();
	// 1-5. Let r be CreateEffect(root, fn): it runs fn with ActiveReaction null (UpdateReaction step 3) and sets the
	//      teardown of r (RunEffect step 8).
	const r = CreateEffect('root', fn);
	// 7. Return a new function destroy that, when called, performs DestroyEffect(r) and returns undefined.
	return () => {
		DestroyEffect(r);
		return undefined;
	};
}

/**
 * InitializeDerivedDeclarator ( declarator ) (sec-initializederiveddeclarator), for `const x = $derived.by(fn)`.
 * Step 4.a performs CreateDerived(fn). A derived declared while a reaction runs is an owned source of that run
 * (step 3 of CreateDerived), like a source created by CreateSource.
 */
export function InitializeDerivedDeclarator(fn) {
	// 4.a. Let d be CreateDerived(fn).
	return CreateDerived(fn);
}

/** CreateStateDeclaration: `let x = $state(v)` (sec-state) for primitive values: CreateSource(v). */
export function CreateState(v) {
	return CreateSource(v);
}
