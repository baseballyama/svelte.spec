import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A label without for and without a labelable descendant is reported (ported from validator/a11y-label-has-associated-control)',
	kind: 'compile-warning',
	warnings: ['a11y_label_has_associated_control', 'a11y_label_has_associated_control']
});
