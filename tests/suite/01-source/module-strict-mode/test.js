import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.javascript"],
	description: "A Svelte module is strict mode code: a with statement is a syntax error",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
