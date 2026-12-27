import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script'],
	description: 'A svelte-ignore comment in a Svelte module suppresses the warnings of the statement it precedes',
	kind: 'compile',
	warnings: []
});
