import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.timing.update"],
	description: "When an effect re-runs, the DOM updates caused by the same changes have already been applied",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[1, '1'], [2, '2']]);
	}
});
