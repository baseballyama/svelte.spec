import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.index-binding'],
	description: "In legacy mode, binding to the index is rejected with constant_binding",
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'constant_binding' }
});
