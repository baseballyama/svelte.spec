import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.tagname"],
	description: "A tag name without a hyphen",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_tagname" }
});
