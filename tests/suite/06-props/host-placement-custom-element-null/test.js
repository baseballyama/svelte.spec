import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: 'customElement={null} does not make the component a custom element',
	kind: 'compile-error',
	error: { code: 'host_invalid_placement' }
});
