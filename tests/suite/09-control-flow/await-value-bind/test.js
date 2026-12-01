import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.value-binding","scope.assign.binding-const"],
	description: "Binding to the then value is rejected with constant_binding",
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
