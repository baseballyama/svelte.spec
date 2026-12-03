import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.teardown-own-writes', 'reactivity.inv.teardown-view'],
	description: 'A teardown that runs during a flush sees its own writes, and deriveds it reads are computed from them, while other sources still show the values from before the batch',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['run 0 0 0', 'teardown 0 7 70', 'run 1 7 70']);
	}
});
