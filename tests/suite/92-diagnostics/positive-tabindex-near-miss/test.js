import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.positive-tabindex'],
	description: 'Zero, negative, non-numeric and dynamic values are not reported',
	kind: 'compile',
	warnings: []
});
