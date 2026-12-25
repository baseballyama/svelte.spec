import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script', 'markup.ignore.unknown-code'],
	description: 'A JavaScript svelte-ignore comment before the opening parenthesis of a parenthesized expression precedes that expression: it suppresses the listed warnings, and its unknown codes are reported',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['unknown_code']
});
