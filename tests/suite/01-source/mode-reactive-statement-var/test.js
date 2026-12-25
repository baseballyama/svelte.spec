import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference', 'mode.runes.reactive-statement'],
	description: 'A var declared inside a reactive statement is not a binding of the instance scope, so $state in the template is a free rune reference',
	kind: 'compile-error',
	error: { code: 'legacy_reactive_statement_invalid' }
});
