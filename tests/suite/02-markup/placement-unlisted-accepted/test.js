import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.placement.parent', 'html.placement.ancestor'],
	description:
		'Nestings that the content model table does not list are accepted without a diagnostic, also when the HTML parser restructures them (how they are rendered is implementation-defined)',
	kind: 'compile',
	warnings: []
});
