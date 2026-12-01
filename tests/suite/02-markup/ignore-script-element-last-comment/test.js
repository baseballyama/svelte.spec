import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.script-element"],
	description: "Only the last comment before the script applies to it",
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['state_referenced_locally']
});
