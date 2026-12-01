import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.runes-list"],
	description: "In runes mode the list ends at a code without a following comma",
	kind: "compile-warning",
	compileOptions: {"runes":true},
	warnings: ["element_invalid_self_closing_tag"]
});
