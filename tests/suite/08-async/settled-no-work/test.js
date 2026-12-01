import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.settled.idle'],
	description: 'settled() resolves when no async work is pending, both after a synchronous change and with no change at all (client only)',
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
