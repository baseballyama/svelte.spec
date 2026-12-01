import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.unsafe-mutation.block'],
	description: 'Writing a source while a block effect evaluates its expression throws state_unsafe_mutation (client only)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
