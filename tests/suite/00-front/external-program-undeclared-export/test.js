import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.program.undeclared-export"],
	description: "export of an undeclared name is not a syntax error of the script: it is rejected by a later early error instead of js_parse_error",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "export_undefined" }
});
