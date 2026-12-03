import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'In legacy mode, the dashed legacy names of a11y codes (and a11y-structure for a11y_figcaption_parent) suppress the warnings',
	kind: 'compile',
	warnings: []
});
