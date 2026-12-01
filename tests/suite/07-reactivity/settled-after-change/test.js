import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.settled', 'batch.settled-idle'],
	description: 'settled() returns a promise that resolves once the current batch has been flushed; with nothing pending it resolves after an empty flush',
	kind: 'runtime',
	async test({ target, assert, logs }) {
		target.querySelector('button').click();
		await new Promise((r) => setTimeout(r, 10));
		assert.deepEqual(logs, ['settled 1', 'settled idle']);
	}
});
