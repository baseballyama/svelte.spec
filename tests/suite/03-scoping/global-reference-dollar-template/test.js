import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.global-reference"],
	description: "An unresolved reference to $ in the template is rejected",
	kind: 'compile-error',
	error: {code: "global_reference_invalid"}
});
