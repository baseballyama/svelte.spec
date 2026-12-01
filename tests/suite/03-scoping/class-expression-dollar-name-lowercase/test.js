import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked","scope.class-expression"],
	description: "A class expression name that starts with $ followed by a lowercase letter is not a reference and is not rejected (proposed expected failure: the reference reports global_reference_invalid)",
	kind: 'compile',
	compileOptions: {runes: true}
});
