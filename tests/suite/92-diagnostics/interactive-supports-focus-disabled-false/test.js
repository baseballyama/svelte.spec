import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.interactive-supports-focus'],
	description: 'disabled="false" is a non-empty static value, so the element counts as disabled and is not reported',
	kind: 'compile',
	warnings: []
});
