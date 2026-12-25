import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute-case'],
	description: 'The flag S of an attribute selector is the flag s',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
