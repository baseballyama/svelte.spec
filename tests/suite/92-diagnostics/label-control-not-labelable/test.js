import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'svelte:self and an HTML tag are not labelable descendants (legacy mode, so svelte:self is not deprecated)',
	kind: 'compile-warning',
	warnings: ['a11y_label_has_associated_control', 'a11y_label_has_associated_control']
});
