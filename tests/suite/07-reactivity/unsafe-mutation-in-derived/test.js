import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.derived'],
	description: 'Writing a source that the derived did not create, while the derived runs, throws state_unsafe_mutation (client and hydrate: the server does not track reactions)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation'
});
