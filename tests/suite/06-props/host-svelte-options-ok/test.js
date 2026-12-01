import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: 'A customElement attribute on svelte:options makes $host() valid',
	kind: 'compile-warning',
	warnings: ['options_missing_custom_element']
});
