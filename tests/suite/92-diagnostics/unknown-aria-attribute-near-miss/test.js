import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.unknown-aria-attribute'],
	description: 'aria-labelledby is an ARIA attribute',
	kind: 'compile',
	warnings: []
});
