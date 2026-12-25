import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.fragment', 'scope.shadowing'],
	description: 'The names of let: directives on an element are in the scope of the element, which encloses that of its content',
	kind: 'compile',
	warnings: []
});
