import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script'],
	description: 'A JavaScript svelte-ignore comment before the call of a render tag suppresses the warning for the whole call',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
