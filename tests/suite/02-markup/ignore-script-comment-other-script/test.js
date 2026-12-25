import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.script'],
	description: 'A JavaScript svelte-ignore comment in the module script applies to the statement it precedes, and not to the first statement of the instance script that follows',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
