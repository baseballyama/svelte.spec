import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script-trailing', 'markup.ignore.script'],
	description: 'A svelte-ignore comment preceded by a line terminator after the previous statement applies to the next declaration',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
