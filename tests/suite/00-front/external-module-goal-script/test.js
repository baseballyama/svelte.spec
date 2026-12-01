import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.module-goal"],
	description: "Scripts are strict mode code: a legacy octal literal is rejected",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "js_parse_error" }
});
