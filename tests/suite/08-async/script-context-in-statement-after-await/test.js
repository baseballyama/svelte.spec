import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.context-restored', 'async.script.effects-after-await'],
	description: 'The component context is restored for the rest of the statement that contains a top-level await: a function called with the awaited value can read context and call onMount (client only: the server is covered by ssr-context-in-statement-after-await)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, logs }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>42 value</p>');
		assert.deepEqual(logs, ['mounted 42']);
	}
});
