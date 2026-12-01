import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: '$host() in a component not compiled as a custom element is rejected',
	kind: 'compile-error',
	error: { code: 'host_invalid_placement' }
});
