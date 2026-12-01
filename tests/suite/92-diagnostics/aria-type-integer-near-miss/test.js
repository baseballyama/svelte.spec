import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.integer'],
	description: '2.0, 1e2 and -3 are integers',
	kind: 'compile',
	warnings: []
});
