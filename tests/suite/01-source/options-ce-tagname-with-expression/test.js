import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.tagname-text-with-expression"],
	description: "A text value containing an expression tag has no static value",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_tagname" }
});
