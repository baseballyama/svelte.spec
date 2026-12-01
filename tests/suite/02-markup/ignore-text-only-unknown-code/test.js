import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.no-node"],
	description: "A svelte-ignore comment followed only by text does not report unknown codes",
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
