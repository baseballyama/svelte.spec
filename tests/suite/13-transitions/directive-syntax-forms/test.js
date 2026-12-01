import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.syntax', 'transition.modifier.local'],
	description: 'Transition directives with and without values, quoted single-expression values, white space around = and modifiers are accepted',
	kind: 'compile',
	warnings: []
});
