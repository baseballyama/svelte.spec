import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-index'],
	description: 'figcaption must be the first or last child of figure',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_index', 'a11y_figcaption_index', 'a11y_figcaption_index', 'a11y_figcaption_index']
});
