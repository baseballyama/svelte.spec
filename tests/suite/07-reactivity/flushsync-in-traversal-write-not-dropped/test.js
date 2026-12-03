import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-lost-updates', 'batch.flushsync.applies', 'batch.flushsync.nested', 'batch.inv.flush-completeness'],
	description: 'A write made by a pre effect after it called flushSync() during the traversal of a flush is processed by that flush (expected failure: the reference drops the batch of the write). Client only: hydration creates the same effects as a mount, so a hydrate run repeats the scenario, and the expected-failure entry is recorded for the client mode',
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['A 0']);
		const [t, s] = target.querySelectorAll('button');
		t.click();
		try {
			flushSync();
			assert.deepEqual(logs, ['A 0', 'A 1']);
		} finally {
			// write the source again, so that a batch the flush left behind completes
			s.click();
			flushSync();
		}
	}
});
