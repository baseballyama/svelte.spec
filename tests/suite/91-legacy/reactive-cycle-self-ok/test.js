import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle'],
	description: 'A statement that reads a variable it also assigns does not form a cycle',
	kind: 'compile',
	warnings: []
});
