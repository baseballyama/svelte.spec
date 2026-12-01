import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.script-element"],
	description: "A svelte-ignore comment before the instance script applies to the whole script",
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
