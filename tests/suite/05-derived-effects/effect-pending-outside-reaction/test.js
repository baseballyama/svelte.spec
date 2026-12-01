import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.pending.outside"],
	description: "Calling $effect.pending() when no effect is running throws effect_pending_outside_reaction",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_pending_outside_reaction',
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['before']);
	}
});
