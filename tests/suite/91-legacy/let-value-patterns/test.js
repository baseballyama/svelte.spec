import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.let.syntax'],
	description: 'Near miss: array and object literals that are valid destructuring patterns (with defaults, renamed properties and rest elements) are accepted as let: values',
	kind: 'compile',
	warnings: []
});
