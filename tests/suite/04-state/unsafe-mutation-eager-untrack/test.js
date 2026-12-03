import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.unsafe-mutation.eager'],
	description:
		'Writing outer state inside untrack while the argument of $state.eager is evaluated still throws state_unsafe_mutation (unlike in a derived; client only: the server does not track reactions)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
