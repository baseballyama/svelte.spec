import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend'],
	description: 'A transition whose parameters are a binding declared after a top-level await receives the value of that binding',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs, window }) {
		await new Promise((r) => setTimeout(r, 5));
		await tick();
		target.querySelector('button').click();
		await tick();
		assert.deepEqual(logs, ['ready']);
	}
});
