import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-binding'],
	description: 'Assignments and bindings to members of the then value are accepted',
	kind: 'compile',
	warnings: []
});
