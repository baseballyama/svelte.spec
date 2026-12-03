import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.tagname"],
	description: "customElement=\"null\" is a text value, the tag name \"null\"",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_tagname" }
});
