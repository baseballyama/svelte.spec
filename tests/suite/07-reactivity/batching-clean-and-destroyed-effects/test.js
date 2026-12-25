import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.batching'],
	description: 'Of the effects affected by the writes of a batch, one whose derived keeps its value and one that is destroyed before its turn do not run, and one that writes its own dependency runs again (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['runs 1', 'runs 2']);
	}
});
