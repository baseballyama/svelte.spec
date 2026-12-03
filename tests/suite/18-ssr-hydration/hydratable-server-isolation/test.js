import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydratable.server.isolation', 'api.hydratable.server.context'],
	description: 'Two concurrent renders have independent hydratable tables (each calls fn for the same key and gets its own value, in development mode without hydratable_clobbering although the values differ); a function that calls hydratable, created during a render and called after it from outside any render, throws server_context_required',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { dev: true, experimental: { async: true } },
	runtimeError: 'server_context_required',
	async testServer({ module, assert, logs }) {
		const [a, b] = await module.run();
		assert.htmlEqual(a.body, '<p>k_value_A</p>');
		assert.htmlEqual(b.body, '<p>k_value_B</p>');
		// what each head transfers is checked through hydration by hydratable-server-isolation-transfer (the text of the script is implementation-defined)
		assert.deepEqual(logs.toSorted(), ['fn A', 'fn B']);
		module.call_later();
	}
});
