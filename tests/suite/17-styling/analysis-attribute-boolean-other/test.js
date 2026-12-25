import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.attribute'],
	description: 'An attribute other than class and style without a value matches only the selector without a value, also next to class: and style: directives',
	kind: 'compile-warning',
	warnings: ['css_unused_selector']
});
