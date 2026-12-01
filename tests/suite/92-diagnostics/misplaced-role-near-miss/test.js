import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.misplaced-role'],
	description: 'A role on a visible element is fine',
	kind: 'compile',
	warnings: []
});
