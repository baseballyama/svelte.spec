import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.reserved"],
	description: "annotation-xml is reserved",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_reserved_tagname" }
});
