import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.global-reference"],
	description: "An unresolved reference to $ in the script is rejected",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "global_reference_invalid"}
});
