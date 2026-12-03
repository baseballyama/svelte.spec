import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.tagname"],
	description: "A tag property whose value is a number literal",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_tagname" }
});
