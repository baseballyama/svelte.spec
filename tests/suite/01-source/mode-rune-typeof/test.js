import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference'],
	description: 'typeof $host is a rune reference: the component is in runes mode, where a rune that is not called is an error',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'rune_missing_parentheses' }
});
