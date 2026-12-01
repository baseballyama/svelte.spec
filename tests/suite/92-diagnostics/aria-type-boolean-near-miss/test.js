import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.boolean'],
	description: 'true and false are accepted',
	kind: 'compile',
	warnings: []
});
