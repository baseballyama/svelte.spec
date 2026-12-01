import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.legacy-syntax"],
	description: "svelte:component, svelte:self and svelte:fragment are accepted with the general syntax",
	kind: 'compile',
	warnings: []
});
