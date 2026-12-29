import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'reactivity.get.dynamic'],
	description: 'A user effect changes a derived so that it no longer reads a source; a later user effect that writes this source does not re-run the block that reads the derived, although no other batch is pending (expected failure: the reference keeps the edge from the run of the derived during the flush). Client and hydrate only: the server runs no effects',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [off, go] = target.querySelectorAll('button');
		off.click();
		flushSync();
		logs.length = 0;
		go.click();
		flushSync();
		assert.deepEqual(logs, []);
		go.click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
