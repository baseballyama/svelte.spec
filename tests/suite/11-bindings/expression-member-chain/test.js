import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'A member chain rooted in an identifier, with computed and non-computed properties, is a valid binding expression',
	kind: 'compile',
	warnings: []
});
