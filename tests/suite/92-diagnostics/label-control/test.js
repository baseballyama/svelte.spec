import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A label needs for or a labelable descendant',
	kind: 'compile-warning',
	warnings: ['a11y_label_has_associated_control', 'a11y_label_has_associated_control']
});
