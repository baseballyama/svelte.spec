import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.text-placement'],
	description: 'Expressions in the attributes and directives of a table element are not text nodes of its content (near miss)',
	kind: 'compile',
	warnings: []
});
