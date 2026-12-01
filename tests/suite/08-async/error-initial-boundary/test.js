import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.error.boundary'],
	description: 'A rejection of a template await expression or of a top-level await in a child script during creation renders the failed snippet of the nearest boundary (client only: without a transformError option, server rendering rethrows errors caught by boundaries)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>failed: template</p><p>failed: script</p>');
	}
});
