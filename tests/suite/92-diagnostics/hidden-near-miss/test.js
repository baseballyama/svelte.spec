import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.hidden'],
	description: 'aria-hidden on a non-heading element is fine',
	kind: 'compile',
	warnings: []
});
