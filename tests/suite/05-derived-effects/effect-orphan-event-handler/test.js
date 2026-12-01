import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.orphan"],
	description: "Calling $effect from an event handler throws effect_orphan",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [true]);
	}
});
