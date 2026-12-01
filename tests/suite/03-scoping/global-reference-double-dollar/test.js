import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.global-reference"],
	description: "An unresolved reference whose name starts with $$ is rejected",
	kind: 'compile-error',
	error: {code: "global_reference_invalid"}
});
