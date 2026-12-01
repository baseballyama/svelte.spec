import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.group-snippet'],
	description: 'Other bindings to members of a snippet parameter are accepted',
	kind: 'compile',
	warnings: []
});
