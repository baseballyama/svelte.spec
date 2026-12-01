import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.tagname"],
	description: "A tag name that starts with a digit",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_tagname" }
});
