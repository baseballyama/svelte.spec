import { defineTest } from '#harness';

export default defineTest({
	spec: ['options.compile.invalid-value'],
	description: 'A non-string rootDir is rejected for a module compilation too',
	kind: 'compile-error',
	compileOptions: { rootDir: 1 },
	error: { code: 'options_invalid_value' }
});
