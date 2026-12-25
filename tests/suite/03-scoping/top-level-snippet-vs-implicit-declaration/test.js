import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-namespace', 'legacy.reactive.implicit-declaration'],
	description: 'A name that a reactive statement declares implicitly is a binding of the instance scope, also if a snippet has the name',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
