import { defineTest } from '#harness';

export default defineTest({
spec: ["source.bom.module"],
	description: "A Svelte module may start with a byte order mark",
	kind: 'compile',
	warnings: []
});
