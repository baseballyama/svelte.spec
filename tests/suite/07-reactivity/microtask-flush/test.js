import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.microtask', 'batch.microtask-order', 'reactivity.inv.batching'],
	description: 'A write made outside a flush is flushed in a microtask queued by the first write of the batch, so it runs before microtasks queued after that write',
	kind: 'runtime',
	async test({ target, assert, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		await new Promise((r) => setTimeout(r, 0));
		assert.deepEqual(logs, ['sync 0', 'effect 1', 'later microtask 1', 'after await 1']);
	}
});
