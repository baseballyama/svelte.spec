import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend'],
	description: 'An action whose argument is a binding declared after a top-level await runs only after the script step has run, with the value of the binding',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs, window }) {
		await new Promise((r) => setTimeout(r, 5));
		await tick();
		assert.deepEqual(logs, ['ready']);
	}
});
