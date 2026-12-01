import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.javascript"],
	description: "The ECMAScript early error for exporting an undeclared name applies to Svelte modules",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
