import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.no-node","markup.ignore.unknown-code"],
	description: "A svelte-ignore comment that applies to no node does not report unknown codes",
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
