import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: '$host() in a .svelte.js module is rejected',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'host_invalid_placement' }
});
