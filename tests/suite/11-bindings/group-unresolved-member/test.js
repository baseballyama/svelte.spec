import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.unresolved'],
	description: 'bind:group with a member expression whose innermost object does not resolve is accepted, as for other binding names (proposed expected failure: the reference throws an internal error without a code)',
	kind: 'compile',
	warnings: []
});
