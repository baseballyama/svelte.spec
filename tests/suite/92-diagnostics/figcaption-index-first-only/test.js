import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-index'],
	description: 'Only the first figcaption among the children counts: a later figcaption in the middle is not reported',
	kind: 'compile',
	warnings: []
});
