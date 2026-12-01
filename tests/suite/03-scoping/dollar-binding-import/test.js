import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.binding","scope.dollar.depth"],
	description: "An import named $ is rejected",
	kind: 'compile-error',
	error: {code: "dollar_binding_invalid"}
});
