import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked","scope.class-expression"],
	description: "A class expression name that starts with $ in the module script is not a store subscription (proposed expected failure: the reference reports store_invalid_subscription)",
	kind: 'compile',
	compileOptions: {runes: true}
});
