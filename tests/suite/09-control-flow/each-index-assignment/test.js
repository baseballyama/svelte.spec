import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.index-binding","scope.assign.const"],
	description: "Assigning to the index is rejected with constant_assignment",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
