import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.discard', 'async.fork.reverted'],
	description: 'A discarded fork leaves the properties of state proxies that nothing had read before as they were, when its function assigned them, deleted them or truncated their array',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		const [button] = target.querySelectorAll('button');
		await tick();
		button.click();
		await tick();
		assert.deepEqual(logs, ['[{"x":1},{"x":1},[1,2]]']);
	}
});
