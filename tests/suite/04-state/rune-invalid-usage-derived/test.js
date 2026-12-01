import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-usage"],
	description: "In a legacy-mode component, $derived(...) as a declarator initializer in the module script is rejected with rune_invalid_usage",
	kind: 'compile-error',
	error: { code: 'rune_invalid_usage' }
});
