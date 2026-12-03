import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent', 'a11y.figcaption-index'],
	description: 'A figcaption in the middle of figure, or outside figure, is reported (ported from validator/a11y-figcaption-wrong-place)',
	kind: 'compile-warning',
	warnings: ['a11y_figcaption_index', 'a11y_figcaption_parent']
});
