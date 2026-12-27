import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.root-independent', 'reactivity.inv.no-lost-updates'],
	description: "An effect of an effect root runs for a change although an earlier user effect hides, in the same flush, the block in which the root was created (expected failure: the reference misses the change)",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		const button = target.querySelector('button');
		assert.deepEqual(logs, [0]);

		button.click();
		flushSync();
		assert.deepEqual(logs, [0, 1]);

		button.click();
		flushSync();
		assert.deepEqual(logs, [0, 1, 2]);
	}
});
