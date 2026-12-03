import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-parent', 'a11y.figcaption-index'],
	description: 'A figcaption inside an if block inside figure is not reported (ported from validator/a11y-figcaption-in-non-element-block)',
	kind: 'compile',
	warnings: []
});
