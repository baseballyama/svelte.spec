import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.reserved"],
	description: "A reserved custom element name",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_reserved_tagname" }
});
