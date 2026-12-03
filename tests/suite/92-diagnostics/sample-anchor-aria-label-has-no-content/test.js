import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.consider-explicit-label'],
	description: 'An a element with aria-label and no content is not reported (ported from validator/a11y-anchor-aria-label-has-no-content)',
	kind: 'compile',
	warnings: []
});
