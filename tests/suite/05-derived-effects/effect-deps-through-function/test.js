import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.deps.sync"],
	description: "Values read synchronously by functions called from an effect are dependencies",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ assert, target, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);
	}
});
