import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.unknown-code'],
	description: 'An unknown code of a JavaScript svelte-ignore comment before the call of a render tag is reported',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['unknown_code']
});
