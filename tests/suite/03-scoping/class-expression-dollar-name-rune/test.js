import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression'],
	description: 'With no runes option, a class expression named $state counts as a rune reference: the component is in runes mode and is rejected with rune_missing_parentheses',
	kind: 'compile-error',
	error: { code: 'rune_missing_parentheses' }
});
