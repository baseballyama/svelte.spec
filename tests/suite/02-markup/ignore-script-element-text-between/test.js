import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.script-element"],
	description: "Non-white-space text between the comment and the script stops the comment from applying to the script",
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['state_referenced_locally']
});
