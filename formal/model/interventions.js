// The hypotheses that the differential tester can attribute a disagreement to (spec/93-annex-d-formal/02-model.md,
// "Attribution"). A hypothesis is a change of one mechanism: of the source text of the reference (`patches`, applied
// when the module is loaded, see reference-process.js), of one step of the model (`variants`, see reactivity.js), or of
// both, when the model follows the reference in the mechanism. A disagreement is attributed to a set of hypotheses
// when the traces are equal, in full, once the set is applied, and no smaller set has this effect.
//
// - status `defect`: `annex` is the confirmed defect of Annex F that the patch removes. Such disagreements are accepted.
// - status `open`: the mechanism is known, but whether the reference, the specification or neither is wrong was not
//   reviewed. Such disagreements are only accepted if baseline.json lists the seed.
//
// All patches leave async mode alone. `find` must occur exactly once in the file, so another version of the reference
// needs reviewed patches.

export const hypotheses = [
	{
		id: 'retained-edges',
		status: 'defect',
		annex: 'sec-annex-f-model-retained',
		// A write through an edge to a signal that the latest run of a derived did not read marks the derived
		// `maybe-dirty` (it "may need attention"), not `dirty`. The edges themselves are retained.
		patches: [
			{
				file: 'reactivity/batch.js',
				find: `				// don't set a DIRTY reaction to MAYBE_DIRTY
				if (not_dirty) {
					set_signal_status(reaction, status);
				}

				var derived = /** @type {Derived} */ (reaction);`,
				replace: `				if (not_dirty) {
					set_signal_status(
						reaction,
						!async_mode_flag && reaction.dv !== null && !reaction.deps?.includes(signal) ? MAYBE_DIRTY : status
					);
				}

				var derived = /** @type {Derived} */ (reaction);`
			}
		]
	},
	{
		id: 'retained-self-invalidation',
		status: 'open',
		// A write through an edge to a signal that the latest run of a derived did not read does not count as a write of
		// what an effect read (self-invalidation). Annex F does not describe this consequence of retained edges.
		patches: [
			{
				file: 'runtime.js',
				find: `		if ((reaction.f & DERIVED) !== 0) {
			schedule_possible_effect_self_invalidation(`,
				replace: `		if ((reaction.f & DERIVED) !== 0) {
			if (!async_mode_flag && reaction.dv !== null && !reaction.deps?.includes(signal)) continue;
			schedule_possible_effect_self_invalidation(`
			}
		]
	},
	{
		id: 'self-invalidation',
		status: 'defect',
		annex: 'sec-annex-f-model-self',
		// The self-invalidation of an effect is scheduled in a new batch if its own flush left no current batch.
		patches: [
			{
				file: 'runtime.js',
				find: `			/** @type {Batch} */ (current_batch).schedule(`,
				replace: `			Batch.ensure().schedule(`
			}
		]
	},
	{
		id: 'lost-effects',
		status: 'defect',
		annex: 'sec-annex-f-model-lost-effects',
		// A third batch, which the traversal of a batch produced and the merge of that batch into an earlier one drops,
		// is processed once the earlier batch is done. The merge itself still happens (see `merge`).
		patches: [
			{
				file: 'reactivity/batch.js',
				find: `			earlier_batch.#merge(this);

			return earlier_batch;`,
				replace: `			if (!async_mode_flag && current_batch !== null) kept_batches.push(current_batch);
			earlier_batch.#merge(this);

			return earlier_batch;`
			},
			{
				file: 'reactivity/batch.js',
				find: `			batch = batch.#process_step();`,
				replace: `			batch = batch.#process_step();
			while (batch === null && kept_batches.length > 0) {
				var kept = kept_batches.pop();
				if (kept.linked) batch = kept;
			}`
			},
			{
				file: 'reactivity/batch.js',
				find: `var flush_count = 0;`,
				replace: `var kept_batches = [];
var flush_count = 0;`
			}
		]
	},
	{
		id: 'reentered',
		status: 'defect',
		annex: 'sec-annex-f-model-lost-deps',
		// The inner run of a re-entered reaction does not clear the updating flag of the outer run, and the signals
		// that the outer run has read are marked as read by it again.
		patches: [
			{
				file: 'runtime.js',
				find: `		reaction.f ^= REACTION_IS_UPDATING;`,
				replace: `		if ((flags & REACTION_IS_UPDATING) === 0) reaction.f &= ~REACTION_IS_UPDATING;`
			},
			{
				file: 'runtime.js',
				find: `		if (previous_reaction !== null && previous_reaction !== reaction) {
			read_version++;`,
				replace: `		if (previous_reaction !== null) {
			read_version++;`
			},
			{
				file: 'runtime.js',
				find: `			if (untracked_writes !== null) {
				if (previous_untracked_writes === null) {`,
				replace: `			if (untracked_writes !== null && previous_reaction !== reaction) {
				if (previous_untracked_writes === null) {`
			}
		]
	},
	{
		id: 'kept-run',
		status: 'open',
		// A dirty derived is not checked against the previous run that a batch keeps of it (`keep_global_run`).
		patches: [
			{
				file: 'reactivity/deriveds.js',
				find: `	var record = records?.get(derived);

	if (record !== undefined && is_current`,
				replace: `	var record = async_mode_flag ? records?.get(derived) : undefined;

	if (record !== undefined && is_current`
			}
		]
	},
	{
		id: 'dropped-batch',
		status: 'defect',
		annex: 'sec-annex-f-inv-dropped-batch',
		// A batch created during the traversal, after a nested flush ended the one being traversed, is processed next,
		// as step 6 of ProcessBatch now says (found by the invariant check, sec-reactivity-invariants).
		patches: [
			{
				file: 'reactivity/batch.js',
				find: `		// any writes should take effect in a subsequent batch
		current_batch = null;`,
				replace: `		// any writes should take effect in a subsequent batch
		if (async_mode_flag || current_batch === this) current_batch = null;`
			}
		]
	},
	{
		id: 'disconnected',
		status: 'defect',
		annex: 'sec-annex-f-inv-disconnected',
		// A derived that an enclosing run has read is not disconnected when another reaction stops depending on it, as
		// step 2 of RemoveReaction now says (found by the invariant check).
		patches: [
			{
				file: 'runtime.js',
				find: `export let is_destroying_effect = false;`,
				replace: `var enclosing_runs = [];
export let is_destroying_effect = false;`
			},
			{
				file: 'runtime.js',
				find: `	update_version = ++read_version;

	var previous_abort_controller`,
				replace: `	update_version = ++read_version;
	enclosing_runs.push([previous_reaction?.deps ?? null, previous_skipped_deps, previous_deps]);

	var previous_abort_controller`
			},
			{
				file: 'runtime.js',
				find: `		new_deps = previous_deps;
		skipped_deps = previous_skipped_deps;`,
				replace: `		enclosing_runs.pop();
		new_deps = previous_deps;
		skipped_deps = previous_skipped_deps;`
			},
			{
				file: 'runtime.js',
				find: `		(new_deps === null || !includes.call(new_deps, dependency))
	) {`,
				replace: `		(new_deps === null || !includes.call(new_deps, dependency)) &&
		!enclosing_runs.some(
			([deps, skipped, added]) =>
				added?.includes(dependency) || (deps !== null && deps.slice(0, skipped).includes(dependency))
		)
	) {`
			}
		]
	},
	// The following defects were found by the invariant check (sec-reactivity-invariants) in the steps that the
	// specification had in common with the reference. No reviewed patch of the reference exists, so each hypothesis
	// restores the former step in the model (the step as the reference has it); a disagreement that this removes is
	// caused by that step. See the variants of reactivity.js.
	{
		id: 'versions-at-commit',
		status: 'defect',
		annex: 'sec-annex-f-inv-read-version',
		// The version recorded for a dependency is its version when the run ends, so a write made during the run after
		// the read is not seen by IsDirty (`update_dependencies` in runtime.js).
		patches: [],
		variants: ['versions-at-commit']
	},
	{
		id: 'clean-before-teardown',
		status: 'defect',
		annex: 'sec-annex-f-inv-teardown-write',
		// An effect is clean before its teardown runs, so a write of the teardown schedules it again.
		patches: [],
		variants: ['clean-before-teardown']
	},
	{
		id: 'teardown-of-destroyed-run',
		status: 'defect',
		annex: 'sec-annex-f-inv-destroyed-run-teardown',
		// The teardown returned by a run whose effect was destroyed during the run is never called.
		patches: [],
		variants: ['drop-teardown-of-destroyed-run']
	},
	{
		id: 'teardown-repeated',
		status: 'defect',
		annex: 'sec-annex-f-teardown-repeated',
		// A called teardown stays the teardown of its effect: when the next run throws, it is called again before the
		// run after it, or when the effect is destroyed.
		patches: [],
		variants: ['keep-teardown-after-call']
	},
	{
		id: 'schedule-on-attach',
		status: 'defect',
		annex: 'sec-annex-f-inv-detached',
		// Effects that a flush could not reach, because their ancestor was in its first run and not yet in the tree,
		// are not scheduled when that ancestor is added to the tree.
		patches: [],
		variants: ['no-schedule-on-attach']
	},
	{
		id: 'nested-rounds',
		status: 'defect',
		annex: 'sec-annex-f-inv-nested-rounds',
		// A nested flush sets the round counter of the enclosing flush to 0 (`flush` in batch.js).
		patches: [],
		variants: ['reset-rounds-in-nested-flush']
	},
	{
		id: 'collect-twice',
		status: 'defect',
		annex: 'sec-annex-f-effect-collected-twice',
		// A user effect that the traversal creates is collected when it is created and again when the traversal reaches it,
		// so it runs twice in a round if its first run invalidates it (`#traverse` in batch.js).
		patches: [],
		variants: ['collect-twice']
	},
	{
		id: 'mark-running-effect',
		status: 'defect',
		annex: 'sec-annex-f-self-invalidation-dropped',
		// A write marks the running effect through the edges of its previous run, so an effect that writes a source that
		// only its previous run read runs once more (`mark_reactions` in batch.js).
		patches: [],
		variants: ['mark-running-effect']
	},
	{
		id: 'reentered-deps',
		status: 'open',
		// When a run of a re-entered reaction replaced its dependencies, the outer run no longer takes its reads for a
		// prefix of them.
		patches: [
			{
				file: 'runtime.js',
				find: `	var previous_reaction = active_reaction;
	var previous_sources = current_sources;
	var previous_component_context`,
				replace: `	var previous_reaction = active_reaction;
	var previous_reaction_deps = previous_reaction?.deps ?? null;
	function detach_previous() {
		if (
			previous_skipped_deps > 0 &&
			previous_reaction !== null &&
			previous_reaction.deps !== previous_reaction_deps
		) {
			previous_deps = previous_reaction_deps.slice(0, previous_skipped_deps).concat(previous_deps ?? []);
			previous_skipped_deps = 0;
		}
	}
	var previous_sources = current_sources;
	var previous_component_context`
			},
			{
				file: 'runtime.js',
				find: `		// If we are returning to an previous reaction then`,
				replace: `		detach_previous();
		// If we are returning to an previous reaction then`
			},
			{
				file: 'runtime.js',
				find: `		var signal = /** @type {AbortController | null} */ (abort_controller)?.signal;`,
				replace: `		detach_previous();
		var signal = /** @type {AbortController | null} */ (abort_controller)?.signal;`
			}
		]
	},
	{
		id: 'unlinked',
		status: 'open',
		// An effect that read nothing in its run is not removed from the tree if it is still to run.
		patches: [
			{
				file: 'reactivity/batch.js',
				find: `				effect.edges === null &&
				effect.first === null &&`,
				replace: `				(effect.f & (DIRTY | MAYBE_DIRTY)) === 0 &&
				effect.edges === null &&
				effect.first === null &&`
			}
		]
	},
	{
		id: 'merge',
		status: 'open',
		// Wide: batches are not merged outside async mode. Hypotheses marked `last` are only tried when no set of the
		// others explains a disagreement; they name a mechanism, not a defect in it.
		last: true,
		patches: [
			{
				file: 'reactivity/batch.js',
				find: `		const earlier_batch = this.#find_earlier_batch();`,
				replace: `		const earlier_batch = async_mode_flag ? this.#find_earlier_batch() : null;`
			}
		]
	},
	{
		id: 'retention',
		status: 'open',
		// Wide: no previous runs of deriveds, and so no edges, are retained outside async mode.
		last: true,
		patches: [
			{
				file: 'runtime.js',
				find: `		first_batch.next !== null
	) {`,
				replace: `		first_batch.next !== null &&
		async_mode_flag
	) {`
			}
		]
	}
];

/**
 * Not a hypothesis about one program, but about the programs that ran before it in the same process: when a batch is
 * created outside any flush, the batches that are still linked (nothing can process them any more) are unlinked.
 */
export const unlinkLeaked = {
	id: 'unlink-leaked',
	patches: [
		{
			file: 'reactivity/batch.js',
			find: `		if (current_batch === null) {
			const batch = (current_batch = new Batch());`,
			replace: `		if (current_batch === null) {
			if (!async_mode_flag && teardown_context === null) while (first_batch !== null) first_batch.#unlink();
			const batch = (current_batch = new Batch());`
		}
	]
};

export const interventions = [...hypotheses, unlinkLeaked];
