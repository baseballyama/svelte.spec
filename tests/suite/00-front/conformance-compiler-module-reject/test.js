import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.reject', 'conformance.compiler.error-code'],
	description: 'A Svelte module that violates an early error is rejected with the specified code, like a component',
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
