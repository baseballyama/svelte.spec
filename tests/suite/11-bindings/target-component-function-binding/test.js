import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.component'],
	description: 'A getter/setter pair is accepted on a component',
	kind: 'compile',
	warnings: []
});
