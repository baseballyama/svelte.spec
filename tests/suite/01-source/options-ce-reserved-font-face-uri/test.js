import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.reserved"],
	description: "The reserved name font-face-uri",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_reserved_tagname" }
});
