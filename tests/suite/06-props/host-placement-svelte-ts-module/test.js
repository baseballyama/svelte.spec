import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: '$host() in a .svelte.ts module is rejected',
	kind: 'compile-error',
	error: { code: 'host_invalid_placement' }
});
