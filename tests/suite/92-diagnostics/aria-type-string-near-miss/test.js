import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.string'],
	description: 'Non-empty string and id values are accepted',
	kind: 'compile',
	warnings: []
});
