import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.warning.self-closing"],
	description: "A self-closing non-void HTML element warns",
	kind: "compile-warning",
	warnings: ["element_invalid_self_closing_tag","element_invalid_self_closing_tag","element_invalid_self_closing_tag"]
});
