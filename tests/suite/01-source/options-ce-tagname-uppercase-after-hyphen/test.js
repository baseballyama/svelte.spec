import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.tagname"],
	description: "An uppercase letter anywhere is invalid",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_tagname" }
});
