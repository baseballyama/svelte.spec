import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'A legacy slot inside a label counts as a control',
	kind: 'compile',
	warnings: []
});
