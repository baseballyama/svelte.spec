import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.accept', 'conformance.compiler.warnings'],
	description: 'A component for which a warning is required is accepted (language level) and reports the warning (diagnostic level)',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['a11y_missing_attribute']
});
