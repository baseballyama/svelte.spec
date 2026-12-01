import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.general'],
	description: 'Unrestricted bindings are accepted on svelte:body',
	kind: 'compile',
	warnings: []
});
