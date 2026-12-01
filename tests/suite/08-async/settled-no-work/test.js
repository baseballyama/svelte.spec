import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.resolves', 'async.settled.idle'],
	description: 'settled() after a synchronous change resolves once the DOM reflects the change; with no pending change it still resolves (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [update, idle] = target.querySelectorAll('button');

		update.click();
		await tick();
		assert.deepEqual(logs, ['1']);

		idle.click();
		await tick();
		assert.deepEqual(logs, ['1', 'idle']);
	}
});
