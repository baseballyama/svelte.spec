import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'Only the listed codes are suppressed',
	kind: 'compile-warning',
	warnings: ['a11y_no_static_element_interactions']
});
