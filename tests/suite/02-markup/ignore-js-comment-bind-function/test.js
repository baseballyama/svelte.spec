import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script'],
	description: 'A JavaScript svelte-ignore comment before the getter of a bind directive suppresses the warning for the function',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
