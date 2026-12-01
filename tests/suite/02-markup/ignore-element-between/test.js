import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.text-between"],
	description: "An element between the comment and the node ends its effect",
	kind: "compile-warning",
	warnings: ["element_invalid_self_closing_tag"]
});
