import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.depth","scope.dollar.prefix"],
	description: "A class declaration named $C at the top level of the instance script is rejected",
	kind: 'compile-error',
	compileOptions: {runes: false},
	error: {code: "dollar_prefix_invalid"}
});
