import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.prefix', 'scope.dollar.depth'],
	description: 'A for head variable at the top level whose name starts with $ is rejected (legacy mode, so only the depth rule applies)',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'dollar_prefix_invalid' }
});
