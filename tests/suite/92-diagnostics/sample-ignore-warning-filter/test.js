import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.warning-filter'],
	description: 'The warningFilter compile option suppresses a11y warnings by code (ported from validator/ignore-warning-compiler-option)',
	kind: 'compile-warning',
	compileOptions: { warningFilter: (warning) => !['a11y_missing_attribute', 'a11y_misplaced_scope'].includes(warning.code) },
	warnings: ['a11y_distracting_elements']
});
