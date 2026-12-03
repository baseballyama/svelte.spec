import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent', 'a11y.figcaption-index'],
	description: 'A figcaption that is the first or last child of figure is not reported (ported from validator/a11y-figcaption-right-place)',
	kind: 'compile',
	warnings: []
});
