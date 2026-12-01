import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.default-export"],
	description: "A Svelte module may have a default export",
	kind: 'compile',
	warnings: []
});
