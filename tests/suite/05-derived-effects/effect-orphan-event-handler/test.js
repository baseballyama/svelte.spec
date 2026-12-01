import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan"],
	description: "Calling $effect from an event handler throws effect_orphan",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'effect_orphan',
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['before']);
	}
});
