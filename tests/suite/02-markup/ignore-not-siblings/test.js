import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.not-siblings"],
	description: "Only the first following node is affected",
	kind: "compile-warning",
	warnings: ["element_invalid_self_closing_tag"]
});
