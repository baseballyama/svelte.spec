import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.runes.reactive-statement'],
	description: 'A $: statement at the top level of the instance script of a runes-mode component is rejected',
	kind: 'compile-error',
	error: { code: 'legacy_reactive_statement_invalid' }
});
