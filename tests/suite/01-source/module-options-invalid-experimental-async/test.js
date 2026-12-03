import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.invalid-value'],
	description: 'A non-boolean experimental.async is rejected for a module compilation too',
	kind: 'compile-error',
	compileOptions: { experimental: { async: 'yes' } },
	error: { code: 'options_invalid_value' }
});
