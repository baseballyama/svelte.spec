import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent'],
	description: 'figcaption must be a child of figure',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_parent', 'a11y_figcaption_parent']
});
