import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-binding'],
	description: "In legacy mode, assigning to the value of a then clause is rejected with constant_assignment",
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'constant_assignment' }
});
