import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.exports', 'conformance.runtime.exports.experimental-async'],
	description: 'The experimental-async profile provides the exports fork and hydratable of svelte, each a function, in the client and the server runtime',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	test({ module, assert }) {
		assert.deepEqual(module.types, ['function', 'function']);
	},
	testServer({ module, assert }) {
		assert.deepEqual(module.types, ['function', 'function']);
	}
});
