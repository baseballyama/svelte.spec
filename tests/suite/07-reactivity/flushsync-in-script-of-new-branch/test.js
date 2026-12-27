import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'batch.flushsync.nested'],
	description: "An effect in a new branch whose creation calls flushSync() runs, although that flush cannot reach the branch yet",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['inner']);
	}
});
