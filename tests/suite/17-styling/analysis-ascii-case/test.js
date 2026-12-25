import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.type', 'css.analysis.attribute-case'],
	description: 'Names and values are compared ASCII case-insensitively: U+212A KELVIN SIGN is not a form of k',
	kind: 'compile-warning',
	warnings: ['css_unused_selector', 'css_unused_selector']
});
