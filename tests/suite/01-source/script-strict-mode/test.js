import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.script.module-goal","source.script.js-parse-error"],
	description: "Script content is strict mode code: a with statement is a syntax error",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
