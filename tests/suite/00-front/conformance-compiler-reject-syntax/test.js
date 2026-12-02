import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.reject', 'conformance.compiler.error-code'],
	description: 'A component that is not matched by the grammar is rejected (language level) with the specified syntax error code (diagnostic level)',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'expected_block_type' }
});
