import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-binding'],
	description: "Assigning to an identifier declared by a destructuring value pattern is rejected with constant_assignment",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
