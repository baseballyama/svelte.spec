import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-attribute.input-image'],
	description: 'Only a static type of exactly "image" makes the rule apply; alt="" and aria-labelledby satisfy it',
	kind: 'compile',
	warnings: []
});
