import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.exports', 'conformance.runtime.exports.custom-renderers'],
	description: 'The custom-renderers profile provides svelte/renderer with the export createRenderer, a function, in the client and the server runtime',
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert }) {
		assert.equal(module.type, 'function');
	},
	testServer({ module, assert }) {
		assert.equal(module.type, 'function');
	}
});
