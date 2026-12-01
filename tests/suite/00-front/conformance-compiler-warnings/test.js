import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.warnings', 'conformance.diag.compile-warning', 'conformance.diag.code-form'],
	description: 'Each occurrence of a warning condition is reported once',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['a11y_missing_attribute', 'a11y_missing_attribute']
});
