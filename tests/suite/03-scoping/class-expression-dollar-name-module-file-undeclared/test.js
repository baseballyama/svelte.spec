import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression'],
	description: 'Near miss: in a module, a class expression named $C with C undeclared is accepted, because a $C reference there is a global reference and not an error',
	kind: 'compile',
	warnings: []
});
