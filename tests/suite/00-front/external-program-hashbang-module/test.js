import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.program.no-hashbang"],
	description: "A hashbang comment at the start of the module script content is rejected with js_parse_error",
	kind: "compile-error",
	compileOptions: {},
	error: {"code":"js_parse_error"}
});
