import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.missing-parentheses"],
	description: "new $state(0) is rejected: the rune is not the callee of a call",
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
