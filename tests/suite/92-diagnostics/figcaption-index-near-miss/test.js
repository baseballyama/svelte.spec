import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.figcaption-index'],
	description: 'Comments and white-space text are ignored',
	kind: 'compile',
	warnings: []
});
