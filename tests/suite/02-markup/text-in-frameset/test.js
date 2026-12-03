import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.text-placement'],
	description: 'Non-white-space text directly inside frameset is node_invalid_placement',
	kind: 'compile-error',
	error: { code: 'node_invalid_placement' }
});
