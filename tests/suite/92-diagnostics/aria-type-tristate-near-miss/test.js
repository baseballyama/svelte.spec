import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.tristate'],
	description: 'mixed is accepted',
	kind: 'compile',
	warnings: []
});
