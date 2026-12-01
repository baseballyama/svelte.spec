import { defineTest } from '#harness';

export default defineTest({
	spec: ["conformance.profile.legacy"],
	description: "A component without runes that uses await in its template is in runes mode: export let is then rejected",
	kind: "compile-error",
	compileOptions: {"experimental":{"async":true}},
	error: {"code":"legacy_export_invalid"}
});
