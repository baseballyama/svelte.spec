import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-usage"],
	description: "In a legacy-mode component, $state(...) as a declarator initializer in the module script (where there are no store subscriptions) is rejected with rune_invalid_usage",
	kind: 'compile-error',
	error: { code: 'rune_invalid_usage' }
});
