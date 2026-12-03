import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.placement.ancestor'],
	description: 'A dt inside a div inside a dd, with no dl in between, is node_invalid_placement',
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
