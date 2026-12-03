import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.block'],
	description: 'Writing a source while a block effect evaluates its expression throws state_unsafe_mutation (client and hydrate: server rendering runs no block effects, so the check does not apply there; hydration creates the same block effect as a mount)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation'
});
