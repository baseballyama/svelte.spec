import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.placement.parent'],
	description: 'select has no entry in the content model table: hr, script and template children are accepted',
	kind: 'compile',
	warnings: []
});
