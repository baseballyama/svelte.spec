import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autocomplete'],
	description: 'Valid, empty or dynamic values, inputs without type and other elements are fine',
	kind: 'compile',
	warnings: []
});
