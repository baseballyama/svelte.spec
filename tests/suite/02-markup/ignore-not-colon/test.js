import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.syntax"],
	description: "`svelte-ignore:` is not a svelte-ignore comment",
	kind: "compile-warning",
	warnings: ["element_invalid_self_closing_tag"]
});
