import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.index-binding'],
	description: "In legacy mode, assigning to the index is rejected with constant_assignment",
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'constant_assignment' }
});
