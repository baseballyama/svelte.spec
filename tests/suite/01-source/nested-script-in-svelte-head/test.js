import { defineTest } from '#harness';

export default defineTest({
spec: ["source.structure.nested-script"],
	description: "A script element inside <svelte:head> is not a script of the component",
	kind: 'compile',
	warnings: []
});
