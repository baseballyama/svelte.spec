import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-rune-name'],
	description: 'In legacy mode too, an each context named $state is rejected with state_invalid_placement',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'state_invalid_placement' }
});
