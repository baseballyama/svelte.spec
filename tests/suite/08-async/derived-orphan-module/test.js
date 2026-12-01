import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.orphan', 'async.derived.server-module'],
	description: 'An async derived declared at the top level of a .svelte.js module throws async_derived_orphan when the client module is evaluated; on the server it evaluates to the awaited value',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	runtimeError: { client: 'async_derived_orphan' },

	async test({ module }) {
		await module.load();
	},

	async testServer({ assert, module }) {
		const m = await module.load();
		assert.equal(m.get(), 2);
	}
});
