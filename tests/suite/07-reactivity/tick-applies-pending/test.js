import { defineTest } from '#harness';

export default defineTest({
	spec: ['tick.applies-pending', 'tick.idle', 'batch.inv.flush-completeness'],
	description: 'tick() returns a promise that resolves (to undefined) once pending changes are applied; with nothing pending it still resolves',
	kind: 'runtime',
	async test({ target, assert, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		// poll instead of waiting a fixed time: the promise may take more than one macrotask to settle
		for (let i = 0; i < 100 && logs.length < 4; i++) await new Promise((r) => setTimeout(r, 10));
		assert.deepEqual(logs, ['effect 1', 'after tick 1 undefined', 'promise true', 'idle resolved']);
	}
});
