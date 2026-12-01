import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.binding","scope.dollar.depth"],
	description: "In legacy mode $ is rejected at the top level only",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "dollar_binding_invalid"}
});
