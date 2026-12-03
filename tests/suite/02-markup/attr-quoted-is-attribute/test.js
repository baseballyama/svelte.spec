import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.warning.quoted'],
	description: 'An element with an is attribute is a custom element for attribute_quoted; a value with several chunks is not reported',
	kind: 'compile-warning',
	warnings: ['attribute_quoted']
});
