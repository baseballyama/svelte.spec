import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.batching"],
	description: "Several writes to dependencies before a flush cause a single re-run of the effect",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[0, 0], [2, 1]]);
	}
});
