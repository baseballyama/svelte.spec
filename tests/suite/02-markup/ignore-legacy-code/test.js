import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.legacy-code"],
	description: "In runes mode a legacy code warns and does not suppress",
	kind: "compile-warning",
	compileOptions: {"runes":true},
	warnings: ["legacy_code","element_invalid_self_closing_tag"]
});
