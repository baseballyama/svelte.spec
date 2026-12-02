import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.compiler.reject","conformance.compiler.error-code","conformance.diag.compile-error","conformance.diag.code-form"],
	description: "A component with an early error is rejected with the specified code",
	kind: 'compile-error',
	error: { code: "state_invalid_placement" }
});
