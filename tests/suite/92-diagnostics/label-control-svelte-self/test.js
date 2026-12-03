import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'Near miss of label-control-special-element-children: svelte:self without a labelable child is not a labelable descendant (legacy mode)',
	kind: 'compile-warning',
	warnings: ['a11y_label_has_associated_control']
});
