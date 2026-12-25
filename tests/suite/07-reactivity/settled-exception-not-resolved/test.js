import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.settled'],
	description: 'When an effect without an error boundary throws while the batch is processed, the flush does not settle the promise of settled() (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	// the failed flush can leave runtime state behind
	isolate: true,
	async test({ instance, assert, flushSync, logs }) {
		instance.fail();
		assert.throws(() => flushSync(), /effect failed/);
		await new Promise((r) => setTimeout(r, 5));
		assert.deepEqual(logs, []);
	}
});
