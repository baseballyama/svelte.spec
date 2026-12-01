import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.value-binding","scope.assign.const"],
	description: "The catch error is a constant: assigning to it is rejected with constant_assignment",
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
