import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-index'],
	description: 'Near miss of figcaption-index-first-only: when the first figcaption is in the middle, the figure is reported once, although the second figcaption is last',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_index']
});
