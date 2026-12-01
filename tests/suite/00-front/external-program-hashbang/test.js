import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.program.no-hashbang"],
	description: "A hashbang comment at the start of the instance script content is rejected with js_parse_error",
	kind: "compile-error",
	compileOptions: {"runes":true},
	error: {"code":"js_parse_error"}
});
