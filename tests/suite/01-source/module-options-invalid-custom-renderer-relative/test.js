import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.invalid-value', 'options.compile.custom-renderer-value'],
	description: 'A relative experimental.customRenderer path is rejected for a module compilation too',
	kind: 'compile-error',
	compileOptions: { experimental: { customRenderer: './r.js' } },
	error: { code: 'options_invalid_value' }
});
