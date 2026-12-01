import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.quoted"],
	description: "In runes mode a quoted single expression on a custom element warns",
	kind: "compile-warning",
	warnings: ["attribute_quoted"]
});
