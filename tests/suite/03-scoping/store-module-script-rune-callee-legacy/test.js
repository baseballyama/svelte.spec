import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.module-script-rune-callee', 'state.rune.invalid-usage'],
	description:
		'In legacy mode a call of $state that initializes a variable of the module script is rejected, also when state is imported',
	kind: 'compile-error',
	error: { code: 'rune_invalid_usage' }
});
